#import "@preview/tufted:0.1.1"

// Header links: `href: title` for a plain link, or `title: (href: title, ...)`
// for a dropdown menu.
#let header-links = (
  "/": "Home",
  "/lectures/": "Lectures",
  "/assignments/": "Assignments",
  "/policies/": "Policies",
  "Links": (
    "https://piazza.com/class/mk1dsic8wex19w": "Piazza",
    "https://canvas.ucsd.edu": "Canvas",
  ),
)

#let make-header(links) = html.header(html.nav(
  for (key, val) in links {
    if type(val) == dictionary {
      html.elem("span", attrs: (class: "dropdown"), {
        html.elem("span", attrs: (class: "dropdown-toggle", tabindex: "0", role: "button"), key + " ▾")
        html.elem("span", attrs: (class: "dropdown-menu"), {
          for (href, title) in val { html.a(href: href, title) }
        })
      })
    } else {
      html.a(href: key, val)
    }
  },
))

// Same as `tufted.tufted-web`, but with a header that supports dropdowns.
#let site(
  title: "CSE 130: Programming Languages",
  lang: "en",
  css: (
    "https://cdnjs.cloudflare.com/ajax/libs/tufte-css/1.8.0/tufte.min.css",
    "https://fonts.googleapis.com/css2?family=Fira+Code:wght@400;600&display=swap",
    "/assets/tufted.css",
    "/assets/custom.css",
  ),
  content,
) = {
  show: tufted.template-math
  show: tufted.template-refs
  show: tufted.template-notes
  show: tufted.template-figures
  set text(lang: lang)

  html.html(lang: lang, {
    html.head({
      html.meta(charset: "utf-8")
      html.meta(name: "viewport", content: "width=device-width, initial-scale=1")
      html.title(title)
      for css-link in css { html.link(rel: "stylesheet", href: css-link) }
    })
    html.body({
      make-header(header-links)
      html.article(html.section(content))
    })
  })
}

#let template = site

// Centered image from assets/img/, e.g. #fig("dijkstra.jpg", width: 60%).
// `width` is relative to the text column (Tufte CSS: 55% of the section).
#let fig(file, width: 60%, alt: "") = {
  let w = calc.round(width / 1% * 0.55, digits: 2)
  let m = calc.round((55 - w) / 2, digits: 2)
  html.elem("img", attrs: (
    src: "/assets/img/" + file,
    alt: alt,
    class: "lecture-img",
    style: "width: " + str(w) + "%; margin-left: " + str(m) + "%;",
  ))
}

// Image in the right margin (Tufte margin figure), e.g. #side-fig("dijkstra.jpg").
// Place it just before the paragraph it should sit beside.
// `width` is relative to the margin column, e.g. #side-fig("x.png", width: 50%).
// `invert-dark: true` flips dark-on-transparent images (e.g. logos) in dark mode.
#let side-fig(file, width: 100%, alt: "", caption: none, invert-dark: false) = tufted.margin-note({
  html.elem("img", attrs: (
    src: "/assets/img/" + file,
    alt: alt,
    class: if invert-dark { "margin-img invert-dark" } else { "margin-img" },
    style: "width: " + repr(width) + ";",
  ))
  if caption != none { caption }
})

// A named snippet from code/Lectures/<file>.lean, delimited in the Lean source by
//   -- ANCHOR: name
//   ...
//   -- ANCHOR_END: name
// Hidden answers written as /-?-/answer/-?-/ are shown as `???`.
// Fails the build (rather than showing wrong code) if the anchors are missing,
// duplicated or out of order. Usage: #snippet("Basics", "isPos-def")
#let snippet(file, name, lang: "lean") = {
  let path = "/code/Lectures/" + file + ".lean"
  let lines = read(path).split("\n")
  let begin = "-- ANCHOR: " + name
  let end = "-- ANCHOR_END: " + name
  let where-is(marker) = lines.enumerate().filter(((i, l)) => l.trim() == marker).map(((i, l)) => i)
  let (starts, ends) = (where-is(begin), where-is(end))
  let ctx = "snippet \"" + name + "\" in " + path + ": "
  assert(starts.len() == 1, message: ctx + "expected one `" + begin + "`, found " + str(starts.len()))
  assert(ends.len() == 1, message: ctx + "expected one `" + end + "`, found " + str(ends.len()))
  let (s, e) = (starts.first(), ends.first())
  assert(s < e, message: ctx + "`" + end + "` comes before `" + begin + "`")
  let body = lines
    .slice(s + 1, e)
    .filter(l => not l.trim().starts-with("-- ANCHOR"))
    .join("\n")
    .replace(regex("(?s)/-\?-/.*?/-\?-/"), "???")
  raw(body, block: true, lang: lang)
}

// A Typst drawing (e.g. a fletcher or cetz diagram) embedded as an inline SVG,
// centered and scaled to fit; `width` is relative to the full section width.
// Inverted in dark mode (see .diagram-fig in custom.css).
#let diagram-fig(body, width: 80%) = html.elem(
  "div",
  attrs: (class: "diagram-fig", style: "width: " + repr(width) + ";"),
  html.frame(body),
)

// The design recipe as a fletcher diagram (embedded in the HTML as an SVG)
#import "@preview/fletcher:0.5.8": diagram, edge, node
#let recipe = {
  set text(font: "New Computer Modern", size: 11pt)
  let step(pos, n, name, lean, color, id) = node(
    pos,
    align(center, stack(
      spacing: 5pt,
      text(size: 8pt, fill: color.darken(45%), weight: "bold")[STEP #n],
      text(size: 13pt, weight: "bold", name),
      text(size: 8pt, font: "DejaVu Sans Mono", fill: luma(30%), lean),
    )),
    fill: color.lighten(80%),
    stroke: 1pt + color.darken(10%),
    corner-radius: 6pt,
    inset: 8pt,
    width: 22mm,
    name: id,
  )
  diagram(
    spacing: (9mm, 7mm),
    edge-stroke: 1pt + luma(35%),
    mark-scale: 80%,
    step((0, 0), 1, [Tests], [\#guard], rgb("#4c9be8"), <tests>),
    step((1, 0), 2, [Types], [f : A → B], rgb("#9b6ee0"), <types>),
    step((2, 0), 3, [Code], [def f ...], rgb("#3fb27f"), <code>),
    step((3, 0), 4, [Props], [\#check_prop], rgb("#e8a33c"), <props>),
    step((4, 0), 5, [Proofs], [theorem], rgb("#e05d5d"), <proofs>),
    edge(<tests>, <types>, "-|>"),
    edge(<types>, <code>, "-|>"),
    edge(<code>, <props>, "-|>"),
    edge(<props>, <proofs>, "-|>"),
    // below: Plausible finds a counter-example
    edge(<props>, "d,l,u", "-|>", corner-radius: 5pt, label-pos: 0.5, label-side: left, label-sep: 3pt, text(
      size: 9pt,
      fill: luma(30%),
    )[_counter-example?_ fix it!]),
    // above: the proof does not go through
    edge(<proofs>, "u,l,l,d", "-|>", corner-radius: 5pt, label-pos: 0.5, label-side: right, label-sep: 3pt, text(
      size: 9pt,
      fill: luma(30%),
    )[_can't prove it?_ fix it!]),
  )
}

#let shape-boxes = {
  let constructor-box(pos, label, payload, color) = node(
    pos,
    align(center, stack(
      spacing: 8pt,
      block(
        width: 38mm,
        fill: color,
        radius: 6pt,
        inset: (y: 6pt),
        align(center, text(fill: white, weight: "bold", label)),
      ),
      box(
        stroke: 0.8pt + black,
        inset: (x: 9pt, y: 4pt),
        payload,
      ),
    )),
    fill: white,
    stroke: 1.5pt + black,
    corner-radius: 8pt,
    inset: 5pt,
  )

  diagram(
    spacing: (4mm, 0mm),
    constructor-box((0, 0), [`mkCircle`], [`Circle`], rgb("#b92e16")),
    node((1, 0), [or], stroke: none, inset: 0pt),
    constructor-box((2, 0), [`mkRect`], [`Rectangle`], rgb("#ad4c07")),
  )
}

#let data-boxes = {
  let payload-box(label) = box(
    stroke: 0.8pt + black,
    inset: (x: 6pt, y: 4pt),
    label,
  )

  let constructor-box(pos, label, payloads, color) = node(
    pos,
    align(center, stack(
      spacing: 8pt,
      block(
        width: 42mm,
        fill: color,
        radius: 6pt,
        inset: (y: 6pt),
        align(center, text(fill: white, weight: "bold", label)),
      ),
      stack(
        dir: ltr,
        spacing: 5pt,
        ..payloads.map(payload-box),
      ),
    )),
    fill: white,
    stroke: 1.5pt + black,
    corner-radius: 8pt,
    inset: 5pt,
  )

  diagram(
    spacing: (4mm, 0mm),
    constructor-box((0, 0), [C#sub[1]], ([T#sub[11]], [T#sub[12]], [T#sub[..]]), rgb("#b92e16")),
    node((1, 0), [or], stroke: none, inset: 0pt),
    constructor-box((2, 0), [C#sub[2]], ([T#sub[21]], [T#sub[22]], [T#sub[..]]), rgb("#ad4c07")),
    node((3, 0), [or], stroke: none, inset: 0pt),
    constructor-box((4, 0), [C#sub[3]], ([T#sub[31]], [T#sub[32]], [T#sub[..]]), rgb("#c49a1a")),
  )
}

#let _mk-list-box(items) = {
  let nil-box = box(
    fill: white,
    stroke: 1.3pt + black,
    radius: 7pt,
    inset: 4pt,
    block(
      fill: rgb("#b92e16"),
      radius: 5pt,
      inset: (x: 10pt, y: 4pt),
      text(fill: white, weight: "bold", [`nil`]),
    ),
  )

  let cons-box(head, tail) = context {
    let row = stack(
      dir: ltr,
      spacing: 5pt,
      box(
        stroke: 0.8pt + black,
        inset: (x: 6pt, y: 4pt),
        head,
      ),
      tail,
    )
    let w = measure(row).width
    box(
      fill: white,
      stroke: 1.3pt + black,
      radius: 7pt,
      inset: 4pt,
      stack(
        spacing: 5pt,
        block(
          width: w,
          fill: rgb("#ad4c07"),
          radius: 5pt,
          inset: (y: 4pt),
          align(center, text(fill: white, weight: "bold", [`cons`])),
        ),
        row,
      ),
    )
  }

  items.rev().fold(nil-box, (acc, item) => cons-box(item, acc))
}

#let list-boxes(items) = diagram(
  node((0, 0), _mk-list-box(items), stroke: none, inset: 0pt),
)

#let list-example-boxes = diagram(
  spacing: (8mm, 0mm),
  node((0, 0), align(center, stack(spacing: 5pt, [`chars`], _mk-list-box(([`'a'`], [`'b'`], [`'c'`])))), stroke: none, inset: 0pt),
  node((1, 0), align(center, stack(spacing: 5pt, [`pairs`], _mk-list-box(([`(1, true)`], [`(2, false)`])))), stroke: none, inset: 0pt),
)

#let peano-add-boxes = {
  let zero-box = box(
    fill: white,
    stroke: 1.3pt + black,
    radius: 7pt,
    inset: 4pt,
    block(
      fill: rgb("#b92e16"),
      radius: 5pt,
      inset: (x: 10pt, y: 4pt),
      text(fill: white, weight: "bold", [`zero`]),
    ),
  )

  let succ-box(inner, color) = context {
    let w = calc.max(measure(inner).width, 16mm)
    box(
      fill: white,
      stroke: 1.3pt + black,
      radius: 7pt,
      inset: 4pt,
      align(center, stack(
        spacing: 4pt,
        block(
          width: w,
          fill: color,
          radius: 5pt,
          inset: (y: 4pt),
          align(center, text(fill: white, weight: "bold", [`succ`])),
        ),
        inner,
      )),
    )
  }

  let peano-stack(inner, color, count) = {
    let dots = align(center, stack(
      dir: ltr,
      spacing: 4pt,
      text(size: 11pt, weight: "bold", fill: color.darken(15%), [⋮]),
      text(size: 8.5pt, style: "italic", fill: color.darken(15%), [(#count total)]),
    ))
    succ-box(stack(spacing: 3pt, dots, succ-box(inner, color)), color)
  }

  let n-color = rgb("#ad4c07")
  let m-color = rgb("#1f6f8b")

  let n-box = peano-stack(zero-box, n-color, [`n`])
  let m-box = peano-stack(zero-box, m-color, [`m`])
  let sum-box = peano-stack(m-box, n-color, [`n`])

  diagram(
    spacing: (6mm, 0mm),
    node((0, 0), align(center, stack(spacing: 6pt, [`n`], n-box)), stroke: none, inset: 0pt),
    node((1, 0), text(size: 15pt, weight: "bold", [+]), stroke: none, inset: 0pt),
    node((2, 0), align(center, stack(spacing: 6pt, [`m`], m-box)), stroke: none, inset: 0pt),
    node((3, 0), text(size: 15pt, weight: "bold", [=]), stroke: none, inset: 0pt),
    node((4, 0), align(center, stack(spacing: 6pt, [`n + m`], sum-box)), stroke: none, inset: 0pt),
  )
}

// Vertical whitespace between "slides" in lecture notes (was runs of <br>)
#let gap = html.elem("div", attrs: (class: "slide-gap"))

// Lecture notes and static files (PDFs, code) still live on the old site.
#let old-site = "https://ucsd-cse130.github.io/wi26"
#let raw-url(file) = old-site + "/static/raw/" + file
#let lecture-url(name) = old-site + "/lectures/" + name + ".html"
#let gh-url(path) = "https://github.com/ucsd-cse130/wi26/blob/main/" + path
