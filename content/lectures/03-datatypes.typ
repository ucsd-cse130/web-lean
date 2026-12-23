#import "../../config.typ": (
  data-boxes, diagram-fig, gap, list-example-boxes, peano-add-boxes, recipe, shape-boxes, side-fig, snippet, template,
)
#show: template.with(title: "Datatypes and Recursion")

// All Lean code on this page comes from code/Lectures/Datatypes.lean,
// which is checked by `make check` (lake build).
#let code(name) = snippet("Datatypes", name)

= Datatypes and Recursion

== From Built-in Types to Your Own Types

#side-fig("trinity.png", alt: "Expressions, types, and values")

We saw basic types: `Nat`, `Int`, `Bool`, `String`

We saw ways to combine them

- Functions `A -> B`
- Pairs `A × B`

Next:

1. *Define* our own types
2. *Use* those types in functions with
3. *Pattern matching* and *recursion*.

#gap

== Building Datatypes

*Product (each-of):*

The value contains an `T1` _and_ a `T2`

*Sum (one-of):*

The value contains _either_ an `T1` _or_ a `T2`.

*Recursive:*

The value contains a _inner-value_ of _same_ type


#gap

== Product Types: Packing Multiple Values

Sometimes want to pack _many_ values into _one_.

- `PixelPos` is a tuple of _coordinates_ `(x, y)`
- `ImageSize` is a tuple of _dimensions_ `(w, h)`

We can `abbrev` an existing type to give it a name.

#code("aliases")

#gap

== Abbreviations Miss Mixups!

#code("mix_up")

Lean doesn't realize the second call is nonsense...

... as both arguments are `Nat × Nat`!

#gap

== Structures

A `structure` defines a new product type with *named fields*.

#code("records")

A structure has one constructor, called `mk` by default. We can also write a record literal with field names, then use those names to read the fields.

#code("record-values")

#gap

== Structures: Accessing Fields

We can access the _fields_ of the `structure` as per usual

#code("ok-record")

#gap

== The Type Checker is Your Friend

The Lean type checker _prevents_ mixups!

#code("wrong-record")

```
error: Application type mismatch: The argument
  size
has type
  ImageSize
but is expected to have type
  PixelPos
in the application
  isInside size
```

`isInside` expects a `PixelPos` followed by an `ImageSize`.

#gap


== Building Datatypes

*Product (each-of):*

The value contains an `T1` _and_ a `T2`

*Sum (one-of):*

The value contains _either_ an `T1` _or_ a `T2`.

*Recursive:*

The value contains a _inner-value_ of _same_ type


#gap

== Example: Shapes

Lets define two `structures`: a `Circle` and a `Rectangle`.

#code("shapes-structures")

#gap

== Choosing a Shape

Suppose we want to toss a coin to choose which shape to draw.

#code("mixed-shape")

Lean _yells at us_

```
error: Application type mismatch: The argument
  square4
has type
  Rectangle
but is expected to have type
  Circle
in the application
  if round = true then circle2 else square4
```

The branches of an `if` _must have the same type!_

Can you think _why_?

#gap

== Sum Types: `Shape`

Let's define a `Shape` type as *sum type* values are _either_ a `Circle` _or_ a `Rectangle`.

#code("shape")

A `Shape` is _one of_

- `mkCircle` constructor applied to a `Circle`
- `mkRect` constructor applied to a `Rectangle`

Constructor _tags_ the box to say what's inside

#diagram-fig(shape-boxes, width: 55%)

#gap

== Choosing a Shape, Properly

Can use `Shape` to implement the choice function

#code("shape-choose")

*Note*

- `Type.Constructor` _names_ the constructors
- Both branches have type `Shape`

#gap

== QUIZ: Constructing a Circle

What _type_ does Lean report for the constructor?

#code("shape-check")

*A.* Type error

*B.* `Nat -> Shape`

*C.* `Shape`

*D.* `Circle`

*E.* `Circle -> Shape`

#gap

== Shape Constructors

Constructor is a function

- *input* values of the fields
- *output* the value of the constructed sum-type

#diagram-fig(shape-boxes, width: 55%)

#code("shape-constructors")

#gap

== Example: Compute the `area` of a `Shape`

Suppose we have two functions to compute the area of a `Circle` and a `Rectangle` separately.

#code("shape-area-circle-rect")

Lets write `area` to compute the area of a `Shape`

#code("shape-area-match")

Can you spot a _problem_ ?

#gap

== Pattern Matching on a `Shape`

Use `match` to *scrutinize* a `Shape` value and determine
and determine _which case_ it falls into.

```lean
match s with
| .mkCircle c => areaCircle c
| .mkRect r => areaRect r
end
```

`match s with`

1. *Scrutinizes* `s` to see _which tag_ matches,
2. *Binds* the _names_ to corresponding box values,
3. *Evaluates* the corresponding _branch_ expression.

#gap

== Running a Match Expression


If `s` is constructed with `mkCircle`,
- _name_ `c` as that inner `Circle` & _evaluate_ using `c`

If `s` is constructed with `mkRect`,
- _name_ `r` as that inner `Rectangle` & _evaluate_ using `r`

#code("match-eval-example")

#gap

== QUIZ: Missing a Case


Suppose we write

```lean
def quiz (s: Shape): Float :=                     -- (a)
  match s with
  | .mkCircle c => areaCircle c

def tile34 : Rect := { width := 3, height := 4 }  -- (b)

#eval quiz (.mkRect tile34)                       -- (c)
```

What would happen?


*A.* Definition fails at `(a)`

*B.* Definition fails at `(b)`

*C.* Evaluation fails at `(c)`

*D.* Evaluates just fine (`12.0`).


#gap

== QUIZ: Overlapping Shape Patterns

Suppose we write

```lean
def quiz (s: Shape): Float :=                     -- (a)
  match s with
  | .mkRect r => 0.0
  | .mkRect r => areaRect r
  | .mkCircle c => areaCircle c

def tile34 : Rect := { width := 3, height := 4 }  -- (b)

#eval quiz (.mkRect tile34)                       -- (c)
```

*A.* Definition fails at `(a)`

*B.* Definition fails at `(b)`

*C.* Evaluation fails at `(c)`

*D.* Evaluates to `12.0`

*E.* Evaluates to `0.0`


#gap

== Typing a Match Expression

In `match s with ...`, `s` is the *scrutinee*. Each pattern must fit its type. The branches in these examples must also produce a common type.

#gap

== QUIZ: Measurement Types

What type does Lean infer for `measurements`?

#code("shape-match-bad-type")

*A.* `Shape -> Nat`

*B.* `Shape -> Nat × Nat`

*C.* Type error

#gap

== QUIZ: Counting Straight Sides

What is the output type for `straightSides`?

#code("shape-match-good-type")

*A.* `Nat`

*B.* `Shape -> Nat`

*C.* Type error

#gap

// == QUIZ: Counting Straight Sides

// What is the output type for `getRadius`?

// ```lean
// def getRadius (s: Shape) :=
//   match s with
//   | .mkCircle c => c.radius
//   | .mkRect r => false
// ```

// *A.* `Float`

// *B.* `Shape -> Float`

// *C.* Type error

// #gap


== Constructing Datatypes

```lean
inductive T where
  | C1 (x1 : T11) ... (xk : T1k)
  | C2 (x1 : T21) ... (xl : T2l)
  | ...
  | Cn (x1 : Tn1) ... (xm : Tnm)
```

- `T` is the *new datatype*
- `C1 .. Cn` are the *constructors* of `T`

A *value* of type `T` is

- _either_ `C1 v1 .. vk` with `vi : T1i`
- _or_ `C2 v1 .. vl` with `vi : T2i`
- _or_ ...
- _or_ `Cn v1 .. vm` with `vi : Tni`

A `T` value is a *box* which is *one-of*

- Tagged `C1` with values `T11 .. T1k` inside _or_
- Tagged `C2` with values `T21 .. T2l` inside _or_
- ...
- Tagged `Cn` with values `Tn1 .. Tnm` inside

#diagram-fig(data-boxes, width: 85%)

#gap

== Consuming Datatypes: `match` Expression

The `match` expression

```lean
match e with
  | c1 x11 ... => e1
  | c2 x21 ... => e2
  | ...
  | cN xN1 ... => eN
```

has type `T` if

- _Scrutinee_ `e` has some type `D`
- _Patterns_ are exhaustive and non-overlapping
- _Branches_ all have type `T`

#gap

== Building Datatypes

*Product (each-of):*

The value contains an `T1` _and_ a `T2`

*Sum (one-of):*

The value contains _either_ an `T1` _or_ a `T2`.

*Recursive:*

The value contains a _inner-value_ of _same_ type

#gap

== Recursive Types

Let's define a strange datatype `Peano`

#code("peano")

`.zero` is the *base constructor*

- Only tag, _no_ inner-values!

`.succ` is the *recursive constructor*

- The inner-value is _itself_ a `Peano`!

#gap

== EXERCISE: What are some `Peano` values?

What is the _simplest_ `Peano` value you can write?

#code("peano-values-quiz")

#gap

== EXERCISE: Consuming Recursive Data as Input

Write a function `toNat` to convert `Peano` to `Nat`.

*1. Tests*

#code("toNat-tests")

*2. Type* and *3. Code*

#code("toNat")

Write one branch per constructor. In the `.succ` branch, call `toNat` on the number inside.

#gap

== QUIZ: Building a Recursive Value

What does this evaluate to?

#code("int-peano-quiz")

*A.* `2`

*B.* `Peano.zero`

*C.* `Peano.succ Peano.zero`

*D.* `Peano.succ (Peano.succ Peano.zero)`

#gap

== Checking the Conversions

*4. Props:* converting both ways gives back the number you started with.

#code("roundtrip-props")

#code("roundtrip-check")

#gap

== EXERCISE: Add Two Peano Numbers


*1. Tests*

#code("add-tests")

*2. Type* and *3. Code*

#code("add")

Fill in the `???`. Which argument gets smaller?

#diagram-fig(peano-add-boxes, width: 65%)

#gap

== Addition: Prop and Proof

*4. Prop:* converting the sum to `Nat` gives the same result as adding the converted inputs.

#code("add-prop")

#code("add-check")

*5. Proof*

#code("add-proof")

#gap

== EXERCISE: Subtract Two Peano Numbers

Compute `n - m`, stopping at, _i.e._ returning, zero when `n < m`.

*1. Tests*

#code("sub-tests")

*2. Type* and *3. Code*

#code("sub")

Fill in the `???`. When both inputs are successors, what smaller problem remains?

#gap

== Subtraction: Prop and Proof

*4. Prop:* conversion to `Nat` also preserves subtraction.

#code("sub-prop")

#code("sub-check")

*5. Proof*

#code("sub-proof")

#gap

== Recursive Code Mirrors Recursive Data

- *Base case:* solve the simplest input directly.
- *Recursive case:* solve a smaller problem, then use its answer.
- With several inputs, choose which to match on and which get smaller.

#gap

== Recursive Datatypes: Lists

#side-fig("list-tree.png", alt: "A list drawn as a chain of nodes")

`List T` — Unbounded sequence of values of type `T`

```lean
inductive List (T : Type) where
  | nil                              -- base case: empty list
  | cons (head : T) (tail : List T)  -- recursive case: head-followed-by-tail
```

There are two ways to construct lists

```lean
nil       -- creates an empty list
cons h t  -- creates a list with "head" `h` and "tail" `t`
```

#gap

== Lists Syntax

Lean lets you write

#table(
  columns: 2,
  table.header[*Shorthand*][*Instead of*],
  [`[]`], [`nil`],
  [`x :: xs`], [`cons x xs`],
  [`[x1, x2, x3]`], [`x1 :: x2 :: x3 :: []`],
  [`x1 :: x2 :: t`], [`x1 :: (x2 :: t)`],
)

*Cons Operator `::` is Right Associative*

So we can omit the parentheses.

#code("list-cons-examples")

#gap

== List Examples

#code("list-typed-examples")

#diagram-fig(list-example-boxes, width: 95%)

#gap

== QUIZ: Nested Lists

What is the type of `things` defined as

#code("list-things-quiz")

*A.* `List Nat`

*B.* `List Nat × List Nat × List Nat`

*C.* `List (Nat × Nat × Nat)`

*D.* `List (List Nat)`

*E.* `List`

#gap

== List's Values Must Have The SAME Type!

The type `List T` denotes an unbounded sequence of values of type `T`.

Suppose you write a list

#code("list-oops")

There is no `T` that we can use

- The last element is not a `Nat`
- The first two elements are not `Char`!

*Result: Mysterious Type Error!*

#gap

== Let's Write Some Functions

#diagram-fig(recipe)

- *Step 1:* Write some *tests*
- *Step 2:* Write the *type*
- *Step 3:* Write the *code*
- *Step 4:* Write a *prop* and check it

#gap

== PRACTICE: Functions Producing Lists

Let's write a function `copy3` that

- takes an input `x` and
- returns a list with _three_ copies of `x`

*1. Tests*

#code("copy3-tests")

*2. Type* and *3. Code*

#code("copy3")

*4. Prop*

#code("copy3-prop")

#code("copy3-check")

#gap

== PRACTICE: `clone`

Write a function `clone` such that `clone n x` returns a list with `n` copies of `x`.

*1. Tests*

#code("clone-tests")

*2. Type* and *3. Code*

#code("clone")

*4. Prop*

#code("clone-prop")

#code("clone-check")

#gap

== How does `clone` execute?

_(Substituting equals-by-equals!)_

```lean
clone 3 100
  ==> ???
```

#gap

== EXERCISE: `range`

Write a function `range` such that `range i j` returns the list of values `[i, i+1, ..., j]`.

*1. Tests*

#code("range-tests")

*2. Type* and *3. Code*

#code("range")

*4. Prop*

#code("range-prop")

#code("range-check")

#gap

== Functions Consuming Lists

So far: how to _produce_ lists.

*Next:* how to _consume_ lists!

#gap

== EXERCISE: `firstElem`

Let's write a function `firstElem` such that `firstElem xs` returns the _first_ element of `xs` if it is a non-empty list, and `0` otherwise.

*HINT:* How do we _extract_ values from a list?

*1. Tests*

#code("firstElem-tests")

*2. Type* and *3. Code*

#code("firstElem")

*4. Prop*

#code("firstElem-prop")

#code("firstElem-check")

#gap

== QUIZ: Mystery on Lists

Suppose we have the following `mystery` function

#code("list-mystery")

What does `mystery [10, 20, 30]` evaluate to?

*A.* `10`

*B.* `20`

*C.* `30`

*D.* `3`

*E.* `0`

#gap

== EXERCISE: Summing a List

Write a function `sumList` such that `sumList [x1, ..., xn]` returns `x1 + ... + xn`.

*1. Tests*

#code("sumList-tests")

*2. Type* and *3. Code*

#code("sumList")

*4. Prop*

#code("sumList-prop")

#code("sumList-check")

#gap

== EXERCISE: `take`

Let's write a function `take` to take the first `n` elements of a list `xs`.

*1. Tests*

#code("take-tests")

*2. Type* and *3. Code*

#code("take")

*4. Prop*

#code("take-prop")

#code("take-check")

#gap

== EXERCISE: `drop`

A function to `drop` the first `n` elements of a list.

*1. Tests*

#code("drop-tests")

*2. Type* and *3. Code*

#code("drop")

*4. Prop*

#code("drop-prop")

#code("drop-check")

#gap

== EXERCISE: Append Two Lists

*1. Tests*

#code("append-tests")

*2. Type* and *3. Code*

#code("append")

Fill in the `???`. Which list do we recurse on? Which list goes at the end?

#gap

== Append: Prop and Proof

*4. Prop:* the length of the result is the sum of the lengths.

#code("append-prop")

#code("append-check")

*5. Proof*

#code("append-proof")

#gap

== Some Useful Library Functions

```lean
-- Length of a list
List.length : List α -> Nat

-- Append two lists
(++) : List α -> List α -> List α

-- Are two lists equal?
(==) : List α -> List α -> Bool
```

You can search for library functions on #link("https://loogle.lean-lang.org/")[Loogle]!

#gap

== Example: A Calculator

Represent integer expressions like `(4 + 3) * (3 - 6)`.

#code("expr")

The `.num` constructor is the base case. Each operator has two subexpressions.

#code("expr-values")

#gap

== EXERCISE: Evaluate an Expression

*1. Tests*

#code("eval-tests")

*2. Type* and *3. Code*

#code("eval")

Fill in the `???`. What should we do with the values of the subexpressions?

#gap

== Evaluation: Prop and Proof

*4. Prop:* adding an expression for zero leaves the result unchanged.

#code("eval-prop")

#code("eval-check")

*5. Proof*

#code("eval-proof")

#gap

== QUIZ: Binary Trees I

#side-fig("tree-data-node.png", alt: "Binary tree with values at internal nodes")

Which constructor types describe binary trees with values at the *internal nodes*?

*A.* `leaf : Tree` and `node : Int -> Tree -> Tree`

*B.* `leaf : Tree` and `node : Tree -> Tree -> Tree`

*C.* `leaf : Tree` and `node : Int -> Tree -> Tree -> Tree`

*D.* `leaf : Int -> Tree` and `node : Tree -> Tree -> Tree`

*E.* `leaf : Int -> Tree` and `node : Int -> Tree -> Tree -> Tree`

#gap

== A Binary Tree in Lean

#side-fig("tree-data-node.png", alt: "Tree rooted at 1 with children 2 and 4, and 3 under 2")

#code("tree")

#code("tree-value")

#gap

== EXERCISE: How Deep Is a Tree?

An empty leaf has depth zero. An internal node adds one level above its deepest subtree.

*1. Tests*

#code("depth-tests")

*2. Type* and *3. Code*

#code("depth")

#gap

== Depth: Prop and Proof

*4. Prop:* swapping the left and right subtrees leaves the depth unchanged.

#code("depth-prop")

#code("depth-check")

*5. Proof*

#code("depth-proof")

#gap

== QUIZ: Binary Trees II

#side-fig("tree-data-leaf.png", alt: "Binary tree with values at the leaves")

Which constructor types describe binary trees with values at the *leaves*?

*A.* `leaf : Tree` and `node : Int -> Tree -> Tree`

*B.* `leaf : Tree` and `node : Tree -> Tree -> Tree`

*C.* `leaf : Tree` and `node : Int -> Tree -> Tree -> Tree`

*D.* `leaf : Int -> Tree` and `node : Tree -> Tree -> Tree`

*E.* `leaf : Int -> Tree` and `node : Int -> Tree -> Tree -> Tree`

#gap

== A Tree with Values at the Leaves

#code("leaf-tree")

#gap

== The Long Arc of History

Pattern matching is a _very_ old PL idea ...

- Variants of LISP from 1970 by #link("https://personal.cis.strath.ac.uk/conor.mcbride/FVMcB-PhD.pdf")[Fred McBride]

... but added to Python 3.10 in 2020 nearly *50 years later*

- #link("https://peps.python.org/pep-0622/")[PEP 622]

```python
def make_point_3d(pt):
    match pt:
        case (x, y):
            return Point3d(x, y, 0)
        case (x, y, z):
            return Point3d(x, y, z)
        case Point2d(x, y):
            return Point3d(x, y, 0)
        case Point3d(_, _, _):
            return pt
        case _:
            raise TypeError("not a point we support")
```





#gap

== Recursion and the Call Stack

Recursion often follows the structure of the input directly. A call with work left to do after it returns usually needs a *stack frame*.

#code("fac")

```
fac 4
  ==> 4 * fac 3
  ==> 4 * (3 * fac 2)
  ==> 4 * (3 * (2 * fac 1))
  ==> 4 * (3 * (2 * (1 * fac 0)))
  ==> 4 * (3 * (2 * (1 * 1)))
  ==> 24
```

The pending multiplications accumulate on the stack. With enough calls, the computation can run out of stack space.

#gap

== QUIZ: Tail Recursion

A recursive call is in *tail position* if the function can return its result directly.

#code("fac")

Is `fac` tail recursive?

*A.* Yes

*B.* No

#gap

== EXERCISE: Tail-Recursive Factorial

Carry the product computed so far as an *accumulator*.

*1. Tests*

#code("fac-tests")

*2. Type* and *3. Code*

#code("facTR")

Fill in the `???`. What should `loop` return at zero? When should it multiply?

#gap

== Tracing the Accumulator

```
facTR 4
  ==> loop 1 4
  ==> loop 4 3
  ==> loop 12 2
  ==> loop 24 1
  ==> loop 24 0
  ==> 24
```

Each recursive call returns the answer directly. Lean's compiler can turn the self tail call into a loop with constant call-stack space.

#gap

== Factorial: Prop and Proof

*4. Prop:* both implementations return the same number for every input.

#code("fac-prop")

#code("fac-check")

*5. Proof:* first prove what the helper computes for *any* accumulator. Then use that fact with accumulator `1`.

#code("fac-proof")

#gap

== Recap

- Use `structure` for products and `inductive` for constructor alternatives and recursive data.
- Use pattern matching to unpack a constructor. Lean checks that all alternatives are covered.
- Recur on smaller inputs. Use an accumulator when you want every recursive call to return directly.

#diagram-fig(recipe)
