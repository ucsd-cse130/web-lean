#import "../../config.typ": diagram-fig, gap, recipe, snippet, template, tufted
#show: template.with(title: "Higher-Order Functions")

// All Lean code on this page comes from code/Lectures/Hof.lean,
// which is checked by `make check` (lake build).
#let code(name) = snippet("Hof", name)

// Helper for boxed Lean code pattern comparison diagrams
#let c-purple = rgb("#7e22ce")
#let c-green = rgb("#15803d")
#let c-orange = rgb("#c2410c")
#let c-red = rgb("#b91c1c")

#let hi(color, body) = text(fill: color, weight: "bold", body)
#let kw(body) = text(weight: "bold", body)
#let sp(n) = h(n * 0.6em)

#let code-card(..lines) = box(
  fill: white,
  stroke: 1pt + luma(25%),
  radius: 5pt,
  inset: (x: 10pt, y: 7pt),
  align(left, {
    set smartquote(enabled: false)
    text(font: "DejaVu Sans Mono", size: 9pt, stack(spacing: 4pt, ..lines))
  }),
)

#let filter-pattern-fig = align(center, stack(
  spacing: 10pt,
  stack(
    dir: ltr,
    spacing: 10pt,
    code-card(
      [#kw[def] evens (xs: List Int) : List Int :=],
      [#sp(1) #kw[match] xs #kw[with]],
      [#sp(1)| []#sp(6)=> []],
      [#sp(1)| x :: xs => #kw[if] #hi(c-purple)[x % 2 == 0]],
      [#sp(14)#kw[then] x :: evens xs],
      [#sp(14)#kw[else] evens xs],
    ),
    code-card(
      [#kw[def] fourChars (xs: List String) : List String :=],
      [#sp(1) #kw[match] xs #kw[with]],
      [#sp(1)| []#sp(6)=> []],
      [#sp(1)| x :: xs => #kw[if] #hi(c-green)[x.length == 4]],
      [#sp(14)#kw[then] x :: fourChars xs],
      [#sp(14)#kw[else] fourChars xs],
    ),
  ),
  code-card(
    [#kw[def] filter (#hi(c-red)[f]: α → Bool) (xs: List α) : List α :=],
    [#sp(1) #kw[match] xs #kw[with]],
    [#sp(1)| []#sp(6)=> []],
    [#sp(1)| x :: xs => #kw[if] #hi(c-red)[f x]],
    [#sp(14)#kw[then] x :: filter #hi(c-red)[f] xs],
    [#sp(14)#kw[else] filter #hi(c-red)[f] xs],
  ),
))

#let filter-instance-fig = align(center, stack(
  spacing: 10pt,
  // code-card(
  //   [#kw[def] filter #hi(c-red)[f] (xs : List α) : List α :=],
  //   [#sp(1)#kw[match] xs #kw[with]],
  //   [#sp(1)| []#sp(5)=> []],
  //   [#sp(1)| x :: xs =>],
  //   [#sp(3)#kw[if] #hi(c-red)[f x] #kw[then] x :: filter #hi(c-red)[f] xs],
  //   [#sp(3)#kw[else] filter #hi(c-red)[f] xs],
  // ),
  stack(
    dir: ltr,
    spacing: 10pt,
    code-card(
      [#kw[def] evens xs := filter #hi(c-purple)[isEven] xs],
      [#kw[where]],
      [#sp(2)#hi(c-purple)[isEven] (x:Int) := x % 2 == 0],
    ),
    code-card(
      [#kw[def] fourChars xs := filter #hi(c-green)[isFour] xs],
      [#kw[where]],
      [#sp(2)#hi(c-green)[isFour] (x:String) := x.length == 4],
    ),
  ),
))

#let map-pattern-fig = align(center, stack(
  spacing: 10pt,
  stack(
    dir: ltr,
    spacing: 10pt,
    code-card(
      [#kw[def] shout l :=],
      [#sp(1) #kw[match] l #kw[with]],
      [#sp(1)| []#sp(5)=> []],
      [#sp(1)| x :: xs => #hi(c-purple)[x.toUpper] :: shout xs],
    ),
    code-card(
      [#kw[def] squares l :=],
      [#sp(1) #kw[match] l #kw[with]],
      [#sp(1)| []#sp(5)=> []],
      [#sp(1)| x :: xs => #hi(c-green)[(x \* x)] :: squares xs],
    ),
  ),
  code-card(
    [#kw[def] map #hi(c-red)[f] l :=],
    [#sp(1) #kw[match] l #kw[with]],
    [#sp(1)| []#sp(5)=> []],
    [#sp(1)| x :: xs => #hi(c-red)[f x] :: map #hi(c-red)[f] xs],
  ),
))

#let map-instance-fig = align(center, stack(
  spacing: 10pt,
  code-card(
    [#kw[def] map #hi(c-red)[f] (l: List α) : List β :=],
    [#sp(1)#kw[match] l #kw[with]],
    [#sp(1)| []#sp(5)=> []],
    [#sp(1)| x :: xs => #hi(c-red)[f x] :: map #hi(c-red)[f] xs],
  ),
  stack(
    dir: ltr,
    spacing: 10pt,
    code-card([#kw[def] shout xs := map #hi(c-purple)[Char.toUpper] xs]),
    code-card([#kw[def] squares xs := map #hi(c-green)[(fun x => x \* x)] xs]),
  ),
))

#let foldr-pattern-fig = align(center, stack(
  spacing: 10pt,
  stack(
    dir: ltr,
    spacing: 8pt,
    code-card(
      [#kw[def] len l :=],
      [#sp(1)#kw[match] l #kw[with]],
      [#sp(1)| []#sp(5)=> #hi(c-purple)[0]],
      [#sp(1)| \_ :: xs => #hi(c-purple)[1 +] len xs],
    ),
    code-card(
      [#kw[def] sum l :=],
      [#sp(1)#kw[match] l #kw[with]],
      [#sp(1)| []#sp(5)=> #hi(c-green)[0]],
      [#sp(1)| x :: xs => #hi(c-green)[x +] sum xs],
    ),
    code-card(
      [#kw[def] cat l :=],
      [#sp(1)#kw[match] l #kw[with]],
      [#sp(1)| []#sp(5)=> #hi(c-orange)[""]],
      [#sp(1)| x :: xs => #hi(c-orange)[x ++] cat xs],
    ),
  ),
  code-card(
    [#kw[def] foldr #hi(c-red)[f b] l :=],
    [#sp(1)#kw[match] l #kw[with]],
    [#sp(1)| []#sp(5)=> #hi(c-red)[b]],
    [#sp(1)| x :: xs => #hi(c-red)[f] x (foldr #hi(c-red)[f b] xs)],
  ),
))

#let foldr-instance-fig = align(center, stack(
  spacing: 10pt,
  code-card(
    [#kw[def] foldr #hi(c-red)[f b] (l : List α) : β :=],
    [#sp(1)#kw[match] l #kw[with]],
    [#sp(1)| []#sp(5)=> #hi(c-red)[b]],
    [#sp(1)| x :: xs => #hi(c-red)[f] x (foldr #hi(c-red)[f b] xs)],
  ),
  stack(
    spacing: 6pt,
    code-card([#kw[def] len xs := foldr (fun \_ n => #hi(c-purple)[1 + n]) #hi(c-purple)[0] xs]),
    code-card([#kw[def] sum xs := foldr (fun x n => #hi(c-green)[x + n]) #hi(c-green)[0] xs]),
    code-card([#kw[def] cat xs := foldr (fun x s => #hi(c-orange)[x ++ s]) #hi(c-orange)[""] xs]),
  ),
))

#let foldl-pattern-fig = align(center, stack(
  spacing: 10pt,
  stack(
    dir: ltr,
    spacing: 10pt,
    code-card(
      [#kw[def] sumTR xs := helper #hi(c-green)[0] xs],
      [#kw[where]],
      [#sp(2)helper acc l := #kw[match] l #kw[with]],
      [#sp(4)| []#sp(5)=> acc],
      [#sp(4)| x :: xs => helper (#hi(c-green)[acc + x]) xs],
    ),
    code-card(
      [#kw[def] catTR xs := helper #hi(c-orange)[""] xs],
      [#kw[where]],
      [#sp(2)helper acc l := #kw[match] l #kw[with]],
      [#sp(4)| []#sp(5)=> acc],
      [#sp(4)| x :: xs => helper (#hi(c-orange)[acc ++ x]) xs],
    ),
  ),
  code-card(
    [#kw[def] foldl #hi(c-red)[f b] xs := helper #hi(c-red)[b] xs],
    [#kw[where]],
    [#sp(2)helper acc l := #kw[match] l #kw[with]],
    [#sp(4)| []#sp(5)=> acc],
    [#sp(4)| x :: xs => helper (#hi(c-red)[f acc x]) xs],
  ),
))

= Higher-Order Functions

== Plan for this week

*Last week:*

- user-defined _data types_
- using data types with _pattern matching_ and _recursion_
- stack efficiency via _tail recursion_

*This week:*

- code reuse with _higher-order functions_ (HOFs)
- some useful HOFs: `filter`, `map`, and `fold`

#gap

== Recursion is Good...

Recursive code mirrors recursive data...
- *Base constructor* -> Base case
- *Inductive constructor* -> Recursive case

But it can get *repetitive*!

#gap

== Example: `evens`

Let's write a function `evens` that keeps only the even numbers in a list.

*1. Tests*

#code("evens-tests")

*2. Type* and *3. Code*

#code("evens")

*4. Props*

#code("evens-prop")

#code("evens-check")

#gap

== Example: Four-Letter Words

Let's write a function `fourChars` that keeps only strings of length 4.

*1. Tests*

#code("fourChars-tests")

*2. Type* and *3. Code*

#code("fourChars")

*4. Prop*

#code("fourChars-prop")

#code("fourChars-check")

#gap

== Yikes! Most Code is the Same!

Let's rename both functions to `foo`:

```lean
def foo (xs: List Int) : List Int :=
  match xs with
  | []      => []
  | x :: xs => if x % 2 == 0
               then x :: foo xs
               else foo xs

def foo (xs: List String) : List String :=
  match xs with
  | []      => []
  | x :: xs => if x.length == 4
               then x :: foo xs
               else foo xs
```

_Only_ difference is the *condition*

- `x % 2 == 0` vs `x.length == 4`

#gap

== Moral of the Day

*D.R.Y.* Don't Repeat Yourself!

Can we

- _reuse_ the general pattern and
- _plug in_ the custom condition?

#gap

== Higher-Order Functions

General *Pattern*

- expressed as a _higher-order function_
- takes plug-in operations as _arguments_

Specific *Operation*

- passed in as an argument to the HOF

#gap

== The "filter" Pattern

#diagram-fig(filter-pattern-fig, width: 95%)

*General "Library" Pattern:*
- _Traverse_ a list to _select_ elements that satisfy a predicate

*Specific "Client" Operations:*
- _Predicates_ `isEven` and `isFour`

#diagram-fig(filter-instance-fig, width: 90%)

*Avoid duplicating code!*

#gap

== QUIZ: What is the type of `filter`?

#code("filter-refactor")

So what's the type of `filter`?

*A.* `(Int -> Bool) -> List Int -> List Int`

*B.* `(Str -> Bool) -> List Str -> List Str`

*C.* `(α -> Bool) -> List α -> List α`

*D.* `(α -> Bool) -> List α -> List Bool`

*E.* `(α -> β) -> List α -> List β`

#gap

== Type of `filter`

#code("filter-refactor")

For _any type_ `α`

- *Input:* a _predicate_ `α -> Bool` and a _collection_ `List α`
- *Output:* a (smaller) _collection_ `List α`

```lean
filter : (α -> Bool) -> List α -> List α
```

`filter` _does not care_ what the list elements are

- as long as the predicate can handle them

`filter` is _polymorphic_ (generic) in the list element type



#gap

== `filter`: Props and Proofs

*4. Props:* our refactored `evens'` agrees with `evens`, and filtering twice is the same as filtering once (*idempotence*).

#code("filter-props")

#code("filter-check")

*5. Proofs:* true for _any_ predicate `p` and _any_ type `α`!

#code("filter-proof")

#gap

== Example: ALL CAPS!

Let's write `shout` to _uppercase_ every `Char` in a `List`.

*1. Tests*

#code("shout-tests")

*2. Type* and *3. Code*

#code("shout")

// *4. Prop*

// #code("shout-prop")

// #code("shout-check")

#gap

== Example: `squares`

Let's write a function to square every `Int` in a `List`.

*1. Tests*

#code("squares-tests")

*2. Type* and *3. Code*

#code("squares")

// *4. Props*

// #code("squares-prop")

// #code("squares-check")

#gap

== Yikes, Most Code is the Same!

Let's rename both functions to `foo`:

```lean
-- shout
def foo l :=
  match l with
  | []      => []
  | x :: xs => toUpper x :: foo xs

-- squares
def foo l :=
  match l with
  | []      => []
  | x :: xs => (x * x) :: foo xs
```

Let's *refactor* into the *common pattern*!

#gap

== The "map" Pattern

#diagram-fig(map-pattern-fig, width: 92%)

*General "Library" Pattern:*

- _Transform_ each element of a list `l` using `f`

*Specific "Client" Operations*

- `Char.toUpper` and `fun x => x * x`

*1. Tests*

#code("map-tests")

*2. Type* and *3. Code*

#code("map")

Let's refactor `shout` and `squares`:

#code("map-refactor")

// #diagram-fig(map-instance-fig, width: 92%)

#gap

== QUIZ: What is the type of `map`?

```lean
def map f l :=
  match l with
  | []      => []
  | x :: xs => f x :: map f xs
```

*A.* `(Char -> Char) -> List Char -> List Char`

*B.* `(Int -> Int) -> List Int -> List Int`

*C.* `(α -> α) -> List α -> List α`

*D.* `(α -> β) -> List α -> List β`

*E.* `(α -> β) -> List γ -> List δ`

#gap

== Type of `map`

```lean
-- For any types `α` and `β`:
--   if you give me
--   * a transformation from `α` to `β`
--   * a list of `α`s,
--   I'll give you back
--   * a list of `β`s
map : (α → β) → List α → List β
```

*Type says it all!*

- The only meaningful thing a function of this type can do is apply its first argument to elements of the list.
- Search for functions by type on #link("https://loogle.lean-lang.org/")[Loogle]!

Things to try at home:

- Can you write a function `map' : (α -> β) -> List α -> List β` whose behavior is different from `map`?
- Can you write a function `map' : (α -> β) -> List α -> List β` such that `map' f xs` returns a list whose elements are _not_ in `map f xs`?

#gap

== `map`: Props and Proofs

*4. Props:* `map` preserves list length, and two consecutive `map`s can be fused into one (*map fusion*).

#code("map-props")

#code("map-check")

*5. Proofs:* true for _any_ functions `f`, `g` and _any_ list `xs`!

#code("map-proof")

#gap

== QUIZ: Applying `map`

What is the value of `quiz`?

```lean
map : (α → β) → List α → List β
```

#code("map-quiz")

*A.* `[2, 4, 6]`

*B.* `[3, 5]`

*C.* Syntax Error

*D.* Type Error

*E.* None of the above

#gap

== Don't Repeat Yourself

Benefits of *factoring* code with HOFs:

- Reuse iteration pattern
  - think in terms of standard patterns
  - less to write
  - easier to communicate
- Avoid bugs due to repetition

#gap

== Recall: Length of a List

*1. Tests*

#code("len-tests")

*2. Type* and *3. Code*

#code("len")

#gap

== Recall: Summing a List

*1. Tests*

#code("sum-tests")

*2. Type* and *3. Code*

#code("sum")

#gap

== Example: String Concatenation

Let's write a function `cat` to concatenate a list of strings.

*1. Tests*

#code("cat-tests")

*2. Type* and *3. Code*

#code("cat")

*4. Prop*

#code("cat-prop")

#code("cat-check")

#gap

== Can You Spot the Pattern?

```lean
-- len
def foo l :=
  match l with
  | []      => 0
  | _ :: xs => 1 + foo xs

-- sum
def foo l :=
  match l with
  | []      => 0
  | x :: xs => x + foo xs

-- cat
def foo l :=
  match l with
  | []      => ""
  | x :: xs => x ++ foo xs
```

What varies across all three?

- The *base value*: `0`, `0`, `""`
- The *combining operation*: `fun _ n => 1 + n`, `fun x n => x + n`, `fun x s => x ++ s`

#gap

== The "fold-right" Pattern

#diagram-fig(foldr-pattern-fig, width: 95%)

General Pattern

- Recurse on the tail
- Combine the result with the head using some binary operation

*1. Tests*

#code("foldr-tests")

*2. Type* and *3. Code*

#code("foldr")

Let's refactor `sum`, `cat`, and `len` — factor the recursion out!

#code("foldr-refactor")

#diagram-fig(foldr-instance-fig, width: 88%)

Using Lean's placeholder syntax `(· + ·)`, you can write this even more concisely:

#code("foldr-short")

#gap

== How `foldr` Evaluates

```lean
foldr f b [a1, a2, a3, a4]
  ==> f a1 (foldr f b [a2, a3, a4])
  ==> f a1 (f a2 (foldr f b [a3, a4]))
  ==> f a1 (f a2 (f a3 (foldr f b [a4])))
  ==> f a1 (f a2 (f a3 (f a4 (foldr f b []))))
  ==> f a1 (f a2 (f a3 (f a4 b)))
```

Accumulate the values from the *right*.

For example:

```lean
foldr (· + ·) 0 [1, 2, 3, 4]
  ==> 1 + (foldr (· + ·) 0 [2, 3, 4])
  ==> 1 + (2 + (foldr (· + ·) 0 [3, 4]))
  ==> 1 + (2 + (3 + (foldr (· + ·) 0 [4])))
  ==> 1 + (2 + (3 + (4 + (foldr (· + ·) 0 []))))
  ==> 1 + (2 + (3 + (4 + 0)))
```

#gap

== QUIZ: Tracing `foldr`

What does `foldrQuiz` evaluate to?

```lean
def foldr f b l :=
  match l with
  | []      => b
  | x :: xs => f x (foldr f b xs)
```

#code("foldr-quiz")

*A.* Type error

*B.* `[1, 2, 3]`

*C.* `[3, 2, 1]`

*D.* `[[3], [2], [1]]`

*E.* `[[1], [2], [3]]`

#gap

== Tracing `foldr (· :: ·)`

```lean
foldr (· :: ·) [] [1, 2, 3]
  ==> 1 :: (foldr (· :: ·) [] [2, 3])
  ==> 1 :: (2 :: (foldr (· :: ·) [] [3]))
  ==> 1 :: (2 :: (3 :: (foldr (· :: ·) [] [])))
  ==> 1 :: (2 :: (3 :: []))
  ==  [1, 2, 3]
```

#gap

== QUIZ: What is the most general type of `foldr`?

```lean
def foldr f b l :=
  match l with
  | []      => b
  | x :: xs => f x (foldr f b xs)
```

*A.* `(α -> α -> α) -> α -> List α -> α`

*B.* `(α -> α -> β) -> α -> List α -> β`

*C.* `(α -> β -> α) -> β -> List α -> β`

*D.* `(α -> β -> β) -> β -> List α -> β`

*E.* `(β -> α -> β) -> β -> List α -> β`

#gap

== `foldr`: Props and Proof

*4. Props:* our refactored functions agree with the recursive ones, and folding with `::` and `[]` reconstructs the list.

#code("foldr-props")

#code("foldr-check")

*5. Proof*

#code("foldr-proof")

#gap

== Tail-Recursive Fold

```lean
def foldr (f : α → β → β) (b : β) (xs : List α) : β :=
  match xs with
  | []      => b
  | x :: xs => f x (foldr f b xs)
```

Is `foldr` *tail recursive*?

No! It calls `f` on the result of the recursive call.

#gap

== EXERCISE: Tail-Recursive `sum`

Let's write a tail-recursive version `sumTR`!

*1. Tests*

#code("sumTR-tests")

*2. Type* and *3. Code*

#code("sumTR")

*4. Prop*

#code("sumTR-prop")

#code("sumTR-check")

#gap

== Tracing `sumTR`

```lean
sumTR [1, 2, 3]
  ==> helper 0 [1, 2, 3]
  ==> helper 1    [2, 3]    -- 0 + 1 ==> 1
  ==> helper 3       [3]    -- 1 + 2 ==> 3
  ==> helper 6        []    -- 3 + 3 ==> 6
  ==> 6
```

*Note:* `helper` directly returns the result of its recursive call!

#gap

== EXERCISE: Tail-Recursive `cat`

Let's write a tail-recursive version `catTR`!

*1. Tests*

#code("catTR-tests")

*2. Type* and *3. Code*

#code("catTR")

*4. Prop*

#code("catTR-prop")

#code("catTR-check")

#gap

== Tracing `catTR`

```lean
catTR                    ["carne", "asada", "torta"]
  ==> helper ""          ["carne", "asada", "torta"]
  ==> helper "carne"              ["asada", "torta"]
  ==> helper "carneasada"                  ["torta"]
  ==> helper "carneasadatorta"                    []
  ==> "carneasadatorta"
```

*Note:* `helper` directly returns the result of its recursive call!

#gap

== Can You Spot the Pattern?

```lean
-- sumTR
def foo (xs : List Int) : Int :=
  helper 0 xs
where
  helper (acc : Int) (xs : List Int) : Int :=
    match xs with
    | []      => acc
    | x :: xs => helper (acc + x) xs

-- catTR
def foo (xs : List String) : String :=
  helper "" xs
where
  helper (acc : String) (xs : List String) : String :=
    match xs with
    | []      => acc
    | x :: xs => helper (acc ++ x) xs
```

Again: only the *initial accumulator* (`0` vs `""`) and the *step function* (`acc + x` vs `acc ++ x`) differ!

#gap

== The "fold-left" Pattern

#diagram-fig(foldl-pattern-fig, width: 95%)

General Pattern

- Use a helper function with an extra accumulator argument
- To compute the new accumulator, combine the current accumulator with the head using some binary operation

*1. Tests*

#code("foldl-tests")

*2. Type* and *3. Code*

#code("foldl")

Let's refactor `sumTR` and `catTR` — factor the tail-recursion out!

#code("foldl-refactor")

#gap

== QUIZ: Tracing `foldl`

What does `foldlQuiz` evaluate to?

```lean
def foldl f b xs :=
  helper b xs
where
  helper acc l :=
    match l with
    | []      => acc
    | x :: xs => helper (f acc x) xs
```

#code("foldl-quiz")

*A.* Type error

*B.* `[1, 2, 3]`

*C.* `[3, 2, 1]`

*D.* `[[3], [2], [1]]`

*E.* `[[1], [2], [3]]`

#gap

== How `foldl` Evaluates

```lean
foldl f b                             [x1, x2, x3, x4]
  ==> helper b                        [x1, x2, x3, x4]
  ==> helper (f b x1)                     [x2, x3, x4]
  ==> helper (f (f b x1) x2)                  [x3, x4]
  ==> helper (f (f (f b x1) x2) x3)               [x4]
  ==> helper (f (f (f (f b x1) x2) x3) x4)          []
  ==> f (f (f (f b x1) x2) x3) x4
```

Accumulate the values from the *left*.

For example:

```lean
foldl (· + ·) 0                       [1, 2, 3, 4]
  ==> helper 0                        [1, 2, 3, 4]
  ==> helper (0 + 1)                     [2, 3, 4]
  ==> helper ((0 + 1) + 2)                  [3, 4]
  ==> helper (((0 + 1) + 2) + 3)               [4]
  ==> helper ((((0 + 1) + 2) + 3) + 4)          []
  ==> (((0 + 1) + 2) + 3) + 4
```

#gap

== Left vs. Right

```lean
foldl f b [x1, x2, x3]  ==> f (f (f b x1) x2) x3  -- Left

foldr f b [x1, x2, x3]  ==> f x1 (f x2 (f x3 b))  -- Right
```

For example:

```lean
foldl (· + ·) 0 [1, 2, 3]  ==> ((0 + 1) + 2) + 3  -- Left

foldr (· + ·) 0 [1, 2, 3]  ==> 1 + (2 + (3 + 0))  -- Right
```

Different types!

```lean
foldl : (β → α → β) → β → List α → β  -- Left

foldr : (α → β → β) → β → List α → β  -- Right
```

#gap

== `foldl`: Props and Proof

*4. Props:* for addition, `foldl` and `foldr` agree — while folding with `::` from the left _reverses_ the list!

#code("foldl-props")

#code("foldl-check")

*5. Proof:* just like `facTR`, first generalize the accumulator `acc`, then plug in `0`.

#code("foldl-proof")

#gap

== Higher-Order Functions

Iteration patterns over collections:

- *Filter* values in a collection given a _predicate_
- *Map* (iterate) a given _transformation_ over a collection
- *Fold* (reduce) a collection into a value, given a _binary operation_ to combine results

HOFs can be put into libraries to enable modularity

- Data structure *library* implements `map`, `filter`, `fold` for its collections
  - generic efficient implementation
  - generic optimizations: `map f (map g xs) = map (f ∘ g) xs`
- Data structure *clients* use HOFs with specific operations
  - no need to know the implementation of the collection

Foundation of

- "big data" revolution e.g. _MapReduce_, _Spark_, _TensorFlow_, _PyTorch_
- "web programming" revolution e.g. _React_, _Angular_, _Svelte_

#diagram-fig(recipe)
