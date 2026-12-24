#import "../../config.typ": diagram-fig, gap, recipe, snippet, template, tufted
#import "@preview/fletcher:0.5.8": diagram, edge, node
#show: template.with(title: "Binary Search Trees & How to Specify It!")

// All Lean code on this page comes from code/Lectures/BSTHughes.lean,
// which is checked by `make check` (lake build).
#let code(name) = snippet("BSTHughes", name)

// A small BST diagram showing the ordering invariant for `t123`
#let bst-fig = {
  set text(font: "New Computer Modern", size: 10pt)
  let kv(pos, k, v, id) = node(
    pos,
    align(center, stack(
      spacing: 2pt,
      text(weight: "bold", fill: rgb("#1f6f8b"), k),
      text(size: 8.5pt, font: "DejaVu Sans Mono", v),
    )),
    fill: rgb("#eaf4f8"),
    stroke: 1.2pt + rgb("#1f6f8b"),
    corner-radius: 6pt,
    inset: 6pt,
    width: 24mm,
    name: id,
  )
  let leaf-node(pos, id) = node(
    pos,
    text(size: 8.5pt, fill: luma(45%), [`leaf`]),
    fill: luma(95%),
    stroke: 0.8pt + luma(60%),
    corner-radius: 4pt,
    inset: 4pt,
    name: id,
  )
  diagram(
    spacing: (6mm, 9mm),
    edge-stroke: 1pt + luma(35%),
    kv((1.5, 0), [`2`], [`"two"`], <root>),
    kv((0.5, 1), [`1`], [`"one"`], <left>),
    kv((2.5, 1), [`3`], [`"three"`], <right>),
    leaf-node((0, 2), <ll>),
    leaf-node((1, 2), <lr>),
    leaf-node((2, 2), <rl>),
    leaf-node((3, 2), <rr>),
    edge(<root>, <left>, "-|>", label: text(size: 8.5pt, fill: rgb("#b92e16"))[`< 2`], label-side: right),
    edge(<root>, <right>, "-|>", label: text(size: 8.5pt, fill: rgb("#15803d"))[`> 2`], label-side: left),
    edge(<left>, <ll>, "-|>"),
    edge(<left>, <lr>, "-|>"),
    edge(<right>, <rl>, "-|>"),
    edge(<right>, <rr>, "-|>"),
  )
}

// Hoare's 1972 commuting diagram for model-based testing
#let hoare-diagram = {
  set text(font: "New Computer Modern", size: 11pt)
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
    spacing: (28mm, 14mm),
    edge-stroke: 1pt + luma(30%),
    mark-scale: 85%,
    box-node((0, 0), [`t`], [BST], rgb("#4c9be8"), <t>),
    box-node((1, 0), [`kvs`], [sorted list], rgb("#3fb27f"), <kvs>),
    box-node((0, 1), [`t'`], [BST], rgb("#4c9be8"), <t2>),
    box-node((1, 1), [`kvs'`], [sorted list], rgb("#3fb27f"), <kvs2>),
    edge(<t>, <kvs>, "-->", label: [`toList` (abstraction)], label-side: left),
    edge(<t2>, <kvs2>, "-->", label: [`toList` (abstraction)], label-side: right),
    edge(<t>, <t2>, "-|>", label: [`insert k v`], label-side: right),
    edge(<kvs>, <kvs2>, "-|>", label: [`modelInsert k v`], label-side: left),
  )
}

= Binary Search Trees & How to Specify It!

== Plan for This Week

#diagram-fig(recipe)

So far, our *Props* (Step 4) were simple one-liners.

*This week:* A case study on *Binary Search Trees* — and *how to write great specifications!*

_(Adapted from John Hughes, #link("https://doi.org/10.1007/978-3-030-47147-7_4")["How to Specify It!: A Guide to Writing Properties of Pure Functions"], 2020.)_

#gap

== The Oracle Problem

Writing a *unit test* for `reverse` is easy:

#code("reverse-test")

What happens when we try to write a *property* instead?

```lean
def propReverse : Prop :=
  ∀ xs : List Int, xs.reverse = ???
```

We don't know `xs` in advance! What goes in `???`?

- We _could_ write `predictRev xs` — but that just *replicates* `reverse`!
- *Expensive* (just as complex as the code) and *low value* (copies the same bugs!).

*Golden Rule:* _"Avoid replicating your code in your tests."_

#gap

== Properties Without an Oracle

Instead of predicting the exact output, state a *property* of the result!

For example, `reverse` is its own inverse:

#code("reverse-prop")

Plausible tests `propReverseInv` on ~100 random lists.

#gap

== QUIZ: Is `reverse (reverse xs) = xs` Enough?

Suppose a buggy developer writes:

```lean
def badReverse (xs : List α) : List α := xs
```

Does `badReverse` pass `∀ xs : List Int, badReverse (badReverse xs) = xs`?

*A.* Yes — so this property alone is _too weak_!

*B.* No — Plausible finds a counter-example immediately.

*C.* Type error.

#gap

== Shrinking Counter-Examples

What happens when a property _fails_? Try a wrong property:

#code("reverse-wrong-prop")

#code("reverse-wrong-check")

Plausible reports:

```
Found a counter-example!
xs := [0, 1]
issue: [1, 0] = [0, 1] does not hold
(6 shrinks)
```

*Shrinking:* Plausible doesn't show the giant random list that failed first!

- It greedily searches for a *minimal* failing input.
- `[0, 1]` is the smallest list of two distinct integers — *every part* is relevant to the failure!

#gap

== Our Running Example: Binary Search Trees

We want to build a *finite map* from keys to values using a *Binary Search Tree (BST)*.

#code("bst-type")

#code("nil")

Every branch node holds:

- a `left` subtree (all keys *smaller* than `key`)
- a `key` and its associated `val`
- a `right` subtree (all keys *greater* than `key`)

#gap

== Visualizing a BST

#code("sample-tree")

#diagram-fig(bst-fig, width: 70%)

The *BST ordering invariant*:

- Every key in the _left_ subtree is strictly `<` the node's key.
- Every key in the _right_ subtree is strictly `>` the node's key.

#gap

== The BST API

We will implement and specify five core operations:

- `nil : BST α` — the empty map
- `find (k : Key) (t : BST α) : Option α` — look up a key (`some v` or `none`)
- `insert (k : Key) (v : α) (t : BST α) : BST α` — insert or _update_ a key
- `delete (k : Key) (t : BST α) : BST α` — remove a key
- `union (t1 t2 : BST α) : BST α` — merge two maps (*left-biased*: `t1` wins on ties)

Plus two helper operations:

- `toList (t : BST α) : List (Key × α)` — in-order list of `(key, val)` pairs
- `keys (t : BST α) : List Key` — sorted list of keys

#gap

== EXERCISE: `find`

Look up a key `k` in a BST `t` (returning `some v` if found, `none` otherwise).

*1. Tests*

#code("find-tests")

*2. Type* and *3. Code*

#code("find")

#gap

== EXERCISE: `insert`

Insert `(k, v)` into `t`. If `k` is already present, *update* its value to `v`.

*1. Tests*

#code("insert-tests")

*2. Type* and *3. Code*

#code("insert")

#gap

== EXERCISE: `delete`

Remove key `k` from `t`. When deleting a node with two children, replace it with the *minimum* entry of its right subtree (`deleteMin`).

*1. Tests*

#code("delete-tests")

*2. Type* and *3. Code*

#code("delete")

#gap

== Implementing `union` and `toList`

`union` merges two BSTs, keeping `t1`'s value whenever a key appears in both:

#code("union")

#code("union-tests")

And `toList` flattens a BST in-order (left, root, right); `keys` uses `map` from last week!

#code("toList")

#code("toList-tests")

#gap

== Now: How Do We _Specify_ Our BST?

John Hughes gives *five systematic approaches* to writing properties:

1. *Validity Testing* (Invariants)
2. *Postconditions*
3. *Metamorphic Properties*
4. *Inductive Properties*
5. *Model-Based Properties*

Let's apply _all five_ to our BST in Lean!

#gap

== Approach 1: Validity Testing

_"Every operation should return valid results."_

Many data structures have *invariants* beyond being well-typed.

For a BST, every left key must be `< k` and every right key must be `> k`:

#code("valid")

#code("valid-tests")

*Tip from Hughes:* `valid` is $O(n^2)$ — and that's *great*!

- Prefer the *obviously correct* check over a clever $O(n)$ one in tests.
- Generated trees are small, and bugs in test helpers are painful to find!

#gap

== Generating Random BSTs

If we let Lean derive `Arbitrary` structurally, it will generate *unsorted, invalid* trees!

Instead, generate a random list of `(key, val)` pairs and `foldr` with `insert`:

#code("fromList")

#code("arbitrary-tree")

Notice how we filter `rawShrink` with `valid` — _why_? Let's see what happens if we don't!

#gap

== "Test Your Tests!"

Suppose we define a naive structural shrinker `rawShrink` that shrinks subtrees, keys, and values:

#code("raw-shrink")

Does `rawShrink` preserve the BST invariant? Let's _test the shrinker_!

#code("raw-shrink-prop")

#code("raw-shrink-check")

```
Found a counter-example!
t := branch leaf 0 0 (branch leaf 1 0 leaf)
issue: [branch leaf 0 0 (branch leaf 0 0 leaf), ...] = [] does not hold
```

*Shrinking key `1` to `0` broke the BST invariant!*

That's why our `Shrinkable Tree` filters out invalid shrinks: `(rawShrink t).filter valid`.

#gap

== Testing the Generator & Shrinker

Always test your *generator* and *shrinker* first!

#code("test-your-tests")

Why? Suppose `insert` had a bug that created *duplicate keys*.

- Because `Arbitrary Tree` calls `insert`, it would feed *invalid trees* to `delete` and `union`!
- `propDeleteValid` and `propUnionValid` would fail with *false positives* even though `delete` and `union` are bug-free!
- Checking `propArbitraryValid` immediately points the finger at the generator / `insert`.

#gap

== Validity Properties for the BST API

Check that every constructor/mutator preserves `valid`:

#code("validity-props")

#code("validity-check")

#gap

== QUIZ: Are Validity Properties Enough?

Suppose someone implements *every* BST operation as:

```lean
def insert (k : Key) (v : α) (t : BST α) : BST α := nil
def delete (k : Key) (t : BST α) : BST α         := nil
def union  (t1 t2 : BST α) : BST α               := nil
```

Which of our validity properties fail?

*A.* `propInsertValid`

*B.* `propDeleteValid`

*C.* `propUnionValid`

*D.* *None of them!* Every single one passes!

#gap

== Approach 2: Postconditions

_"Postconditions relate return values to arguments of a single call."_

Ask: *What should be true immediately after calling `f`?*

#code("post-props")

#code("post-check")

Notice two subtleties:

- `propInsertPostSameKey` specializes `k' = k` (random `k` and `k'` rarely collide!).
- `propUnionPost` forces us to specify *left-bias* via `<|>` (`find k t1` wins over `find k t2`).

#gap

== Postconditions for `find`?

How do we write a postcondition for `find k t` without reimplementing `find`?

*Key trick:* *Construct a test case whose outcome is easy to predict!*

- After `insert k v t`, `k` _must_ be present with value `v`.
- After `delete k t`, `k` _must_ be absent.

#code("find-post-props")

#code("find-post-check")

`propInsertDeleteComplete` checks that *every* tree can be written in one of these two forms — so we aren't missing any tricky tree shapes!

#gap

== Approach 3: Metamorphic Properties

_"Related calls return related results."_

Even if we can't predict the result of one call, we can relate *two calls*!

Suppose we insert `(k', v')` and `(k, v)` in _either order_:

#code("meta-eq-prop")

Let's check it with Plausible!

#code("meta-eq-check")

```
Found a counter-example!
k := 0, v := -1, k' := 1, v' := -1, t := branch leaf (-1) (-1) leaf
issue: branch ... (branch (branch leaf 0 (-1) leaf) 1 (-1) leaf)
     = branch ... (branch leaf 0 (-1) (branch leaf 1 (-1) leaf)) does not hold
```

*Oops!* Different insertion orders produce *different tree shapes* with the *same contents*!

#gap

== Equality vs. Equivalence

As a *finite map*, we shouldn't care about tree shape — only the key-value pairs inside!

Define *equivalence* `≃` by comparing `toList`:

#code("equiv")

Now let's try simple commutativity under `≃`:

#code("meta-comm-prop")

#code("meta-comm-check")

```
Found a counter-example!
k := 0, v := 1, k' := 0, v' := -1, t := leaf
issue: [(0, 1)] = [(0, -1)] does not hold
```

*Aha!* When `k = k'`, order _does_ matter: *"the last insert wins!"*

#gap

== Metamorphic Properties for BSTs

Handling `k == k'` gives clean, passing metamorphic laws across all pairs of operations:

#code("meta-props")

#code("meta-check")

With $O(n)$ operations, there are $O(n^2)$ pairs to relate — a rich source of properties!

#gap

== QUIZ: Strong vs. Weak Metamorphic Properties

Instead of `if k == k' then ... else ...`, what if we guard with a precondition `k ≠ k'`?

#code("meta-weak")

What is the danger of `propInsertInsertWeak`?

*A.* It is slower to run.

*B.* It fails on valid BSTs.

*C.* *It skips duplicate keys* — so a bug when updating an existing key escapes detection!

*D.* Lean rejects `k ≠ k'` in `#check_prop`.

#gap

== Approach 4: Inductive Properties

_"Inductive proofs inspire inductive tests."_

Some pairs of metamorphic properties form a *complete specification* by induction!

Consider `union` — base case (`nil`) + inductive step (`insert`):

#code("inductive-union")

*Hidden assumption:* Can _every_ tree (including trees produced by `delete` and `union`) be built using only `nil` and `insert`?

#gap

== Testing Completeness of `insert`

Collect a tree's entries in *pre-order* (`insertions`) and rebuild it with `foldl` + `insert`:

#code("insertions")

Now check *structural equality* `=` (not just `≃`!) on random trees, `delete`, and `union`:

#code("insert-complete")

This proves two things at once:
1. `propUnionNil` + `propUnionInsert` cover *every* reachable tree.
2. Generating random trees via `insert` can reach *every* tree shape the API can build!

#gap

== Approach 5: Model-Based Properties

_"Abstract away from details to simplify properties."_

In 1972, Tony Hoare showed how to specify a data structure by mapping it to a *simpler abstract model* so that this diagram commutes:

#diagram-fig(hoare-diagram, width: 70%)

- *Concrete data:* `BST α`
- *Abstract model:* sorted association list `List (Key × α)` (no duplicate keys)
- *Abstraction function:* `toList`

#gap

== Building the Abstract Model

Our model operations are tiny functions on sorted lists (using `filter` and `foldr`!):

#code("model-ops")

*Watch out!* If we forget `deleteKey` in `modelInsert`:

#code("model-bad-prop")

#code("model-bad-check")

```
Found a counter-example!
k := -1, v := 0, t := branch leaf (-1) 0 leaf
issue: [(-1, 0)] = [(-1, 0), (-1, 0)] does not hold
```

Plausible catches bugs in the *model* just as fast as bugs in the *code*!

#gap

== Complete Specification via the Model

With the corrected model, we need just *one property per operation*:

#code("model-props")

#code("model-check")

If every commuting diagram holds, *any* sequence of BST operations behaves identically to the abstract sorted map!

#gap

== Bug Hunting in Action!

Let's plant *Bug #3* from Hughes's paper: `insert` forgets to update an existing key!

#code("bug-no-update")

It *passes* validity AND the weak metamorphic property:

#code("bug-passes")

But the *model-based property* catches it immediately (and shrinks to a 1-node tree!):

#code("bug-model-prop")

#code("bug-model-check")

```
Found a counter-example!
k := -1, v := 0, t := branch leaf (-1) 1 leaf
issue: [(-1, 1)] = [(-1, 0)] does not hold
(10 shrinks)
```

#gap

== Comparing the Approaches (Hughes §5)

Hughes planted *8 realistic bugs* in `insert`, `delete`, and `union`, and measured how well — and how *fast* — each style caught them:

#table(
  columns: 4,
  align: (left, center, center, left),
  table.header[*Approach*][*Bugs Found*][*Mean Tests to Fail*][*Trade-off*],
  [Validity], [3 / 8], [—], [Essential for invariants & generators, misses logic bugs],
  [Postconditions], [8 / 8], [77], [Probes only _one_ random key per test],
  [Metamorphic], [8 / 8], [56], [No model needed, but needs many properties],
  [Model-Based], [8 / 8], [*5.8*], [Checks _every_ key at once; needs a simple model],
)

*Why is model-based 10× faster?* After calling `union t1 t2`, `propUnionModel` checks *every* key in the tree at once, while `propUnionPost` only probes *one* random key!

#gap

== A Note on Test Distribution (Hughes §4.6)

Remember why we wrote `{maxSize := 4}` on `propInsertInsertComm`?

- With large random `Int` keys, two keys `k` and `k'` almost *never collide*!
- In Hughes's measurements with default `Int`, a random key `k` was *absent* from a random tree `t` nearly *80% of the time*!
- Choosing a *smaller key range* increases collisions — testing updates, deletions of present keys, and `union` overlaps much more thoroughly!

*Lesson:* Good properties _and_ good test distributions work hand in hand.

#gap

== Step 5: From Random Testing to Formal Proofs!

Plausible checks ~100 random trees — awesome for finding bugs fast.

In *Lean*, we can go one step further and *prove* properties for *every possible tree*!

#code("bst-proofs")

#gap

== Proving the BST Invariant

We can even prove `InsertValid` — `insert` _always_ preserves the BST invariant, for _any_ key, value, and valid tree:

#code("bst-proof-valid")

- *Step 4 (Plausible):* cheap, fast feedback while designing and debugging.
- *Step 5 (Lean Proofs):* ironclad mathematical certainty for *all* inputs!

#gap

== Recap: How to Specify It!

1. *Validity:* check data invariants — and *test your generators and shrinkers!*
2. *Postconditions:* relate a call's output to its inputs (or construct predictable inputs).
3. *Metamorphic:* relate *two calls* (use *equivalence* `≃` when representation shapes vary).
4. *Inductive:* base case + inductive step (check generator completeness with `=`).
5. *Model-Based:* map concrete data to a simpler abstract model — *best ROI when a simple model exists!*

#diagram-fig(recipe)
