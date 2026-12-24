#import "../../config.typ": diagram-fig, gap, recipe, snippet, template, tufted
#import "@preview/fletcher:0.5.8": diagram, edge, node
#show: template.with(title: "Binary Search Trees & Specifications")

// All Lean code on this page comes from code/Lectures/BST.lean,
// which is checked by `make check` (lake build).
#let code(name) = snippet("BST", name)

// Colors for highlighting matching code & English descriptions (matches 04-hof.typ)
#let c-purple = rgb("#7e22ce")
#let c-blue   = rgb("#1d4ed8")
#let c-orange = rgb("#c2410c")
#let c-green  = rgb("#15803d")

#let hi(color, body) = text(fill: color, weight: "bold", body)
#let kw(body) = text(weight: "bold", body)
#let sp(n) = h(n * 0.6em)

#let info-card(title, ..lines) = box(
  fill: white,
  stroke: 1pt + luma(25%),
  radius: 5pt,
  inset: (x: 10pt, y: 8pt),
  align(left, stack(
    spacing: 5pt,
    text(weight: "bold", size: 9.5pt, fill: luma(25%), title),
    ..lines,
  )),
)

// Picture of a BST illustrating how ordering cuts the search space in half
#let bst-search-fig = {
  set text(font: "New Computer Modern", size: 10pt)
  let kv(pos, k, v, col, id) = node(
    pos,
    align(center, stack(
      spacing: 2pt,
      text(weight: "bold", fill: col.darken(30%), k),
      text(size: 8pt, font: "DejaVu Sans Mono", v),
    )),
    fill: col.lighten(85%),
    stroke: 1.2pt + col.darken(15%),
    corner-radius: 6pt,
    inset: 5pt,
    width: 22mm,
    name: id,
  )
  diagram(
    spacing: (5mm, 9mm),
    edge-stroke: 1pt + luma(35%),
    kv((2, 0), [`5`], [`"five"`], rgb("#1f6f8b"), <n5>),
    kv((1, 1), [`2`], [`"two"`], rgb("#c2410c"), <n2>),
    kv((3, 1), [`8`], [`"eight"`], rgb("#15803d"), <n8>),
    kv((0.3, 2), [`1`], [`"one"`], rgb("#c2410c"), <n1>),
    kv((1.7, 2), [`3`], [`"three"`], rgb("#c2410c"), <n3>),
    kv((2.6, 2), [`7`], [`"seven"`], rgb("#15803d"), <n7>),
    kv((3.8, 2), [`9`], [`"nine"`], rgb("#15803d"), <n9>),
    edge(<n5>, <n2>, "-|>", label: text(size: 8.5pt, fill: c-orange)[`all < 5`], label-side: right),
    edge(<n5>, <n8>, "-|>", label: text(size: 8.5pt, fill: c-green)[`all > 5`], label-side: left),
    edge(<n2>, <n1>, "-|>"),
    edge(<n2>, <n3>, "-|>"),
    edge(<n8>, <n7>, "-|>"),
    edge(<n8>, <n9>, "-|>"),
  )
}

// Color-coded side-by-side comparison of `inv` in Lean and in English
#let inv-english-fig = align(center, stack(
  dir: ltr,
  spacing: 12pt,
  info-card(
    [Lean Specification],
    {
      set smartquote(enabled: false)
      text(font: "DejaVu Sans Mono", size: 8.5pt, stack(
        spacing: 4pt,
        [#kw[def] inv (t : BST α) : Bool :=],
        [#sp(1)#kw[match] t #kw[with]],
        [#sp(1)| .leaf => true],
        [#sp(1)| .branch l k \_ r =>],
        [#sp(3)#hi(c-purple)[inv l] &&],
        [#sp(3)#hi(c-blue)[inv r] &&],
        [#sp(3)#hi(c-orange)[(keys l).all (· < k)] &&],
        [#sp(3)#hi(c-green)[(keys r).all (· > k)]],
      ))
    },
  ),
  info-card(
    [English Description],
    text(size: 9pt, stack(
      spacing: 6pt,
      [A `leaf` is always a valid BST.],
      [A `branch l k v r` is valid when:],
      [• #hi(c-purple)[left subtree `l` is a valid BST]],
      [• #hi(c-blue)[right subtree `r` is a valid BST]],
      [• #hi(c-orange)[every key in `l` is strictly `< k`]],
      [• #hi(c-green)[every key in `r` is strictly `> k`]],
    )),
  ),
))

// Hoare's commuting diagram for Model-Based Testing
#let hoare-diagram = {
  set text(font: "New Computer Modern", size: 10.5pt)
  let box-node(pos, title, sub, color, id) = node(
    pos,
    align(center, stack(
      spacing: 3pt,
      text(weight: "bold", fill: color.darken(35%), title),
      text(size: 8.5pt, font: "DejaVu Sans Mono", fill: luma(35%), sub),
    )),
    fill: color.lighten(85%),
    stroke: 1pt + color.darken(15%),
    corner-radius: 6pt,
    inset: 7pt,
    width: 30mm,
    name: id,
  )
  diagram(
    spacing: (30mm, 14mm),
    edge-stroke: 1pt + luma(30%),
    mark-scale: 85%,
    box-node((0, 0), [`t`], [BST], rgb("#4c9be8"), <t>),
    box-node((1, 0), [`abs t`], [Assoc], rgb("#3fb27f"), <kvs>),
    box-node((0, 1), [`t'`], [BST], rgb("#4c9be8"), <t2>),
    box-node((1, 1), [`kvs'`], [Assoc], rgb("#3fb27f"), <kvs2>),
    edge(<t>, <kvs>, "-->", label: [`abs`], label-side: left),
    edge(<t2>, <kvs2>, "-->", label: [`abs`], label-side: right),
    edge(<t>, <t2>, "-|>", label: [`BST.op`], label-side: right),
    edge(<kvs>, <kvs2>, "-|>", label: [`Assoc.op`], label-side: left),
  )
}

= Binary Search Trees & Specifications

== Part 0: Lookup Tables with Association Lists

Suppose we want a *lookup table* (finite map) from keys to values:

- Each key maps to a value (`Key := Int`)
- Looking up a key returns `some value` — *first match wins*
- Returns `none` if the key is absent

#code("key-val-types")

#code("assoc-type")

#gap

== Implementing `Assoc` Operations

With an unsorted *association list*, every operation is tiny and obviously correct:

#code("assoc-ops")

#gap

== Unit Tests for `Assoc`

#code("assoc-tests")

- `insert` prepends to the front, so *first match wins* automatically.
- `union` is just `++`, so the *left* table automatically takes priority!
- *The catch:* `Assoc.find` scans the whole list — $O(n)$ time!

#gap

== Part I: Binary Search Trees

How can we make `find` fast ($O(log n)$ on balanced trees) instead of $O(n)$?

Store the `(key, val)` pairs in a *Binary Search Tree (BST)*!

#diagram-fig(bst-search-fig, width: 80%)

Searching for `3`:
- `3 < 5` ⇒ ignore the _entire_ right subtree!
- `3 > 2` ⇒ go right!
- `3 == 3` ⇒ found `"three"`!

#gap

== The `BST` Datatype in Lean

#code("bst-type")

A `BST α` is either:
- `.leaf` (empty tree), or
- `.branch left key val right`

We put the operations in `namespace BST` so they share the same names as `Assoc`:
`empty`, `insert`, `find`, `union`.

#gap

== Candidate Trees

Consider these five trees:

#code("candidate-trees")

#gap

== QUIZ: Which of `t1`–`t5` Are Valid BSTs?

Remember the five trees:
- `t1`: `.leaf`
- `t2`: root `2`, left `1`, right `3`
- `t3`: root `5`, left `(branch (1) 2 leaf)`, right `7`
- `t4`: root `2`, left `4`, right `3`
- `t5`: root `3`, left `(branch leaf 1 (5))`, right `6`

Which ones are *valid* BSTs?

*A.* Only `t2`

*B.* `t1`, `t2`, `t3`

*C.* `t1`, `t2`, `t3`, `t5`

*D.* `t2`, `t3`, `t5`

#gap

== QUIZ: Which Is the Correct BST Invariant?

First, a helper `keys` that collects all keys in a tree:

#code("keys")

Which of `invA`, `invB`, `invC`, `inv` correctly checks the BST invariant?

#code("candidate-invs")

*A.* `invA`

*B.* `invB`

*C.* `invC`

*D.* `inv`

#gap

== Checking Our Candidate Trees Against `inv`

- `invA` misses `t5` (every _immediate_ child looks fine, yet `5 > 3` is in `3`'s left subtree!).
- `invB` forgets to recurse into `l` and `r`.
- `invC` uses `≤`/`≥`, allowing duplicate keys!

With the right `inv`, all five candidate trees behave as expected:

#code("valid-trees-check")

#gap

== Reading `inv`: Code and English Side-by-Side

#diagram-fig(inv-english-fig, width: 95%)

#gap

== Generating Random BSTs for Plausible

To test `∀ t : Tree, ...` with `#check_prop`, Plausible needs a *generator*.

*Bad generator:* derive `Arbitrary` structurally on `leaf` / `branch`:

#code("bad-gen")

#code("bad-gen-check")

```
Found a counter-example!
t := branch leaf 0 0 (branch leaf 0 0 leaf)
issue: false does not hold
```

It generates *invalid, unsorted* trees!

#gap

== A Good Generator for BSTs

*Good generator:* generate a random `Assoc Val` list and `foldr` with `insert` (and filter shrinks with `inv`):

#code("good-gen")

#gap

== QUIZ: Which Generator Is Better, and Why?

*A.* The bad generator (`RawTree`), because it tests more arbitrary tree shapes.

*B.* The good generator (`fromList`), because BST operations assume their inputs satisfy `inv` — feeding invalid trees causes _false positives_!

*C.* Both are equally good once we add enough `#guard` tests.

#gap

== Implementing `BST.empty`

Let's start implementing the `BST` API — first `empty`:

#code("empty")

And check with `#check_prop` that it satisfies `inv`:

#code("empty-inv")

#gap

== Part II: BST Operations — `insert`

Next: `BST.insert k v t` should insert `(k, v)` into `t` (updating `k` if it is already present).

Let's test our instincts on *three buggy variants* first!

#gap

== QUIZ: Buggy Variant `insert1`

#code("insert1")

1. Is `insert1` correct?
2. Will `insert1` pass `propInsert1Inv` (`∀ k v t, inv (insert1 k v t) = true`)?
3. *THINK:* What spec would catch `insert1`?

#code("insert1-inv-check")

`insert1` *passes `inv`*! (A 1-node tree is always a valid BST!)

#gap

== QUIZ: Buggy Variant `insert2`

#code("insert2")

1. Is `insert2` correct?
2. Will `insert2` pass `inv`?
3. *THINK:* What spec catches `insert2`?

#code("insert2-inv-check")

```
Found a counter-example!
k := -1, v := 0, t := branch leaf (-1) 0 leaf
issue: false does not hold
```

`inv` catches `insert2` immediately — inserting an existing key created a duplicate!

#gap

== QUIZ: Buggy Variant `insert3`

#code("insert3")

1. Is `insert3` correct?
2. Will `insert3` pass `inv`?
3. *THINK:* What spec would catch `insert3`?

#code("insert3-inv-check")

`insert3` *passes `inv`*! (Ignoring an update leaves a valid BST!)

#gap

== EXERCISE: Implementing `BST.insert`

Fill in the `???` for the real `BST.insert`:

#code("insert")

Check that it satisfies `inv`:

#code("insert-inv-check")

*Notice:* `inv` caught `insert2`, but `insert1` and `insert3` slipped right past it! We need stronger specs!

#gap

== Part III: BST Operations — `find`

Let's implement `BST.find k t` — and use it to write *postcondition* specs!

#gap

== QUIZ: Buggy Variant `find1`

#code("find1")

1. Is `find1` correct?
2. *THINK:* What concrete `#guard` test exposes the bug?
3. *THINK:* What `#check_prop` spec catches it?

#code("find1-test")

#gap

== EXERCISE: Implementing `BST.find`

Fill in the `???` for `BST.find`:

#code("find")

*1. Unit tests:*

#code("find-tests")

*2. A postcondition spec:* after inserting `(k, v)`, `find k` must return `some v`!

#code("find-insert-same")

Check that `find1` fails it:

#code("find1-spec-check")

```
Found a counter-example!
k := 0, v := 1, t := branch leaf (-1) 1 leaf
issue: none = some 1 does not hold
```

#gap

== Do We Have Enough Specs for `insert`?

Does `propFindInsertSame` catch *all* our buggy `insert` variants?

#code("insert1-still-passes")

*NO!* `insert1` (`insertDiscard`) _still passes_ `propFindInsertSame` because it returns a 1-node tree containing `(k, v)`!

*EXERCISE:* Write a stronger *postcondition* `propInsertPost` that checks _every_ key `k'` (both `k' == k` and `k' != k`):

#code("insert-post")

Now *all three* buggy `insert` variants fail:

#code("insert1-post-check")
#code("insert2-post-check")
#code("insert3-post-check")

#gap

== Part IV: BST Operations — `union`

Next: `BST.union t1 t2` merges two BSTs, with *left-bias* (`t1` wins if a key appears in both).

Again, let's inspect *three buggy variants*!

#gap

== QUIZ: Buggy Variant `union1`

#code("union1")

1. Is `union1` correct?
2. *THINK:* What test exposes the bug?
3. *THINK:* What spec catches it?

#code("union1-inv-check")

```
Found a counter-example!
t1 := branch leaf 0 1 leaf, t2 := branch leaf (-1) 1 leaf
issue: false does not hold
```

`union1` assumes every key in `t1` is smaller than every key in `t2`!

#gap

== QUIZ: Buggy Variant `union2`

#code("union2")

1. Is `union2` correct?
2. *THINK:* What test exposes the bug?
3. *THINK:* What spec catches it?

#code("union2-inv-check")

```
Found a counter-example!
t1 := branch leaf 0 0 (branch leaf 1 0 leaf), t2 := branch leaf 1 0 leaf
issue: false does not hold
```

`union2` assumes `k1 < k2` implies _all_ keys in `t1` are `< k2`!

#gap

== QUIZ: Buggy Variant `union3`

#code("union3")

1. Is `union3` correct?
2. Will `union3` pass `inv`?
3. *THINK:* What test exposes the bug? What spec catches it?

#code("union3-inv-check")

`union3` *passes `inv`*! It always builds a valid BST — but lets `t2` overwrite `t1` whenever `k1 ≥ k2`!

#gap

== EXERCISE: Implementing `BST.union`

Fill in the `???` for `BST.union`:

#code("union")

*Tests & invariant check:*

#code("union-tests")

#code("union-inv-check")

#gap

== Do We Have Enough Specs for `union`?

`inv` caught `union1` and `union2`, but `union3` slipped past `inv`!

*EXERCISE:* Write a *postcondition* `propUnionPost` specifying left-biased lookup with `<|>`:

#code("union-post")

Now *all three* buggy `union` variants fail:

#code("union1-post-check")
#code("union2-post-check")
#code("union3-post-check")

```
Found a counter-example!
t1 := branch leaf 0 1 leaf, t2 := branch leaf 0 0 leaf, k := 0
issue: some 0 = some 1 does not hold
```

#gap

== Part V: Model-Based Specification

Writing postconditions by hand for every operation works — but can we do something even *simpler* and more *complete*?

*Idea (Hoare, 1972):* Test our fast `BST` against the *"golden" reference model* (`Assoc`) we wrote in Part 0!

- `Assoc` is *slow* ($O(n)$), but *obviously correct*.
- Require this diagram to commute for every operation:

#diagram-fig(hoare-diagram, width: 70%)

#gap

== The Abstraction Function `abs`

Map a concrete `BST α` to an abstract `Assoc α` via in-order traversal:

#code("abs")

#gap

== First Attempt: MBT Specs with Plain `=`

Let's write one model-based property per operation using `=`:

#code("mbt-naive-props")

`propFindModel` passes — *but `insert` and `union` FAIL! Why?!*

#code("mbt-insert-eq-check")

```
Found a counter-example!
k := 0, v := 1, t := branch leaf (-1) 1 leaf
issue: [(-1, 1), (0, 1)] = [(0, 1), (-1, 1)] does not hold
```

#code("mbt-union-eq-check")

```
Found a counter-example!
t1 := branch leaf 0 1 leaf, t2 := branch leaf (-1) 1 leaf
issue: [(-1, 1), (0, 1)] = [(0, 1), (-1, 1)] does not hold
```

`Assoc.insert` and `Assoc.union` produce *unsorted* lists (and may keep stale duplicate keys), while `abs` produces a *sorted* list with unique keys!

#gap

== Equivalence `=~=` on Association Lists

Two `Assoc` lists represent the *same lookup table* if normalizing them (sorting by key, keeping the *first match*) yields the same list:

#code("equiv")

#code("equiv-tests")

#gap

== Revisiting MBT Specs with `=~=`

Replace `=` with `=~=` on the list-returning operations:

#code("mbt-props")

All three pass!

#gap

== Catching _Every_ Buggy Variant!

Together, `mbt` and `inv` catch *all 7* buggy variants we wrote today:

#code("bug-mbt-insert1")
#code("bug-mbt-insert2")
#code("bug-mbt-insert3")
#code("bug-mbt-find1")
#code("bug-mbt-union1")
#code("bug-mbt-union2")
#code("bug-mbt-union3")

*Note on `union1`:* `abs (union1 t1 t2)` happens to equal `abs t1 ++ abs t2`, so `inv` is still essential to catch broken BST ordering!

#gap

== Recap: Three Classes of Specifications

#table(
  columns: 3,
  align: (left, left, left),
  table.header[*Class*][*What It Checks*][*BST Examples*],
  [*`inv`* (Invariants)], [Every operation (and generator!) preserves data-structure invariants], [`inv (empty)`, `inv (insert k v t)`, `inv (union t1 t2)`],
  [*`post`* (Postconditions)], [Relates return value of one call to its inputs], [`find k' (insert k v t) = ...`, `find k (union t1 t2) = find k t1 <|> find k t2`],
  [*`mbt`* (Model-Based)], [Concrete ops match a slow-but-obvious reference model up to `=~=`], [`abs (BST.insert k v t) =~= Assoc.insert k v (abs t)`],
)

*Best combination:* *`inv` + `mbt`* — simple to write, catches every bug fast!

#diagram-fig(recipe)
