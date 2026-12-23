# Find all .typ files in content/ that don't start with an underscore in their path
TYP_FILES := $(shell find content -name '*.typ' -not -path '*/_*')

# Map each source file to its output, keeping clean URLs:
#   content/index.typ          -> _site/index.html
#   content/foo/index.typ      -> _site/foo/index.html
#   content/foo.typ            -> _site/foo/index.html
INDEX_FILES := $(filter %index.typ,$(TYP_FILES))
PAGE_FILES  := $(filter-out %index.typ,$(TYP_FILES))
HTML_FILES  := $(patsubst content/%.typ,_site/%.html,$(INDEX_FILES)) \
               $(patsubst content/%.typ,_site/%/index.html,$(PAGE_FILES))

# Lean sources for code snippets (see `snippet` in config.typ)
LEAN_FILES := $(shell find code/Lectures -name '*.lean')

# Every page depends on the shared config, index helpers, and Lean snippets
DEPS := config.typ content/index.typ $(LEAN_FILES)

# The main target 'html' depends on all generated HTML files and assets
html: $(HTML_FILES) assets

# content/foo.typ -> _site/foo/index.html
_site/%/index.html: content/%.typ $(DEPS)
	@mkdir -p $(@D)
	typst compile --root . --features html --format html $< $@

# content/foo/index.typ -> _site/foo/index.html
_site/%.html: content/%.typ $(DEPS)
	@mkdir -p $(@D)
	typst compile --root . --features html --format html $< $@

assets:
	@mkdir -p _site/assets
	@cp -r assets/* _site/assets/

# A clean rule to remove generated files
clean:
	rm -rf _site/*

# Check that all lecture code compiles (tests, expected errors, hidden answers)
check:
	cd code && lake build

.PHONY: html clean assets check server watch dev

PORT ?= 8000

server:
	python3 -m http.server $(PORT) -d _site

# Rebuild automatically whenever a .typ, .lean, or asset file is saved
define WATCH_PY
import os, pathlib, subprocess, time

def snap():
    out = {}
    paths = [pathlib.Path("config.typ")]
    for root, pat in [("content", "*.typ"), ("code/Lectures", "*.lean"), ("assets", "*")]:
        paths += pathlib.Path(root).rglob(pat)
    for p in paths:
        if any(part.startswith(".") for part in p.parts):
            continue
        try:
            if p.is_file():
                out[str(p)] = p.stat().st_mtime_ns
        except OSError:
            pass
    return out

make_cmd = os.environ.get("MAKE", "make")
prev = snap()
print("Watching content/, code/Lectures/, config.typ, assets/ (Ctrl-C to stop)...")
try:
    while True:
        time.sleep(0.3)
        curr = snap()
        changed = [k for k, v in curr.items() if prev.get(k) != v] + [k for k in prev if k not in curr]
        if changed:
            prev = curr
            ts = time.strftime("%H:%M:%S")
            names = ", ".join(sorted(changed))
            print(f"\n[{ts}] Changed: {names}")
            cmd = [make_cmd]
            for f in sorted(changed):
                if f in curr:
                    cmd += ["-W", f]
            cmd.append("html")
            subprocess.run(cmd)
except KeyboardInterrupt:
    pass
endef
export WATCH_PY

watch: html
	@python3 -u -c "$$WATCH_PY"

# Run local server + continuous rebuild together (Ctrl-C stops both)
dev: html
	@bash -c ' \
	  python3 -m http.server $(PORT) -d _site & \
	  PID=$$!; \
	  trap "kill $$PID 2>/dev/null" EXIT INT TERM; \
	  python3 -u -c "$$WATCH_PY"'
