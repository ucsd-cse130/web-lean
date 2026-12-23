#import "../../config.typ": diagram-fig, gap, recipe, snippet, template, tufted
#show: template.with(title: "Recursion on Nat")

// All Lean code on this page comes from code/Lectures/Recursion.lean,
// which is checked by `make check` (lake build).
#let code(name) = snippet("Recursion", name)

= Recursion on `Nat`

== Recap: Recipe

#diagram-fig(recipe)

#gap

== Recursion

A *recursive* function is one that _calls itself_ on a _smaller_ input

- *Base case:* the _simplest_ input, solved directly
- *Recursive case:* solve a _smaller_ problem, then use its answer

Lets write three recursive functions ... following the recipe!


#gap

== EXAMPLE 1: `sumTo`

Write a function that returns the _sum_ of `0, 1, ..., n`

*1. Tests*

#code("sumTo-tests")

*2. Types*

#code("sumTo")

*3. Code:* Fill in the `???` above

#gap

== How does `sumTo 3` Evaluate?

_Substitute equals by equals_ ... just like in Lecture 1!

#code("sumTo-trace")

Lean _checks_ every step of the calculation

#gap

== Lean Checks that Recursion *Terminates*

What's wrong here?

#code("bad")

Lean rejects `bad` ... it cannot show that

```
n - 1 < n
```

which is *false* when `n = 0`, so `bad` would run _forever_!

In `sumTo`, the `if n > 0` _guard_ tells Lean that `n - 1 < n`

#gap

== `sumTo`: Props

*4. Props:* what should be true for _all_ inputs?

#code("sumTo-props")

Check them on random inputs with Plausible

#code("sumTo-check")

#gap

== `sumTo`: Proofs

*5. Proofs:* true for _all_ inputs

#code("sumTo-proof")

(_Induction_ ... which we will return to later in the quarter)

#gap

== EXAMPLE 2: `fib`

Write a function that returns the `n`-th _Fibonacci_ number

```
0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, ...
```

each number is the _sum_ of the previous _two_

*1. Tests*

#code("fib-tests")

*2. Types*

#code("fib")

*3. Code:* Fill in the `???` above (_two_ recursive calls!)

#gap

== `fib`: Props

*4. Props:* what should be true for _all_ inputs?

#code("fib-props")

Check them on random inputs with Plausible

#code("fib-check")

`fib` takes _exponential_ time, so we use _small_ random inputs (`maxSize`)

#gap

== `fib`: Proofs

*5. Proofs:* true for _all_ inputs

#code("fib-proof")

#gap

== EXAMPLE 3: `pow`

Write a function `pow b n` that returns `b` to the power `n`

*1. Tests*

#code("pow-tests")

*2. Types*

#code("pow")

*3. Code:* Fill in the `???` above

#gap

== `pow`: Props

*4. Props:* what should be true for _all_ inputs?

#code("pow-props")

Check them on random inputs with Plausible

#code("pow-check")

#gap

== `pow`: Proofs

*5. Proofs:* true for _all_ inputs

#code("pow-proof")

#gap

== Recap

#diagram-fig(recipe)

*Recursion*

- *Base case:* solve the _simplest_ input directly
- *Recursive case:* call _yourself_ on a _smaller_ input
- Lean _checks_ that the input gets smaller, so recursion *terminates*

*Recipe:* every function gets _tests_, _types_, _code_, _props_ and _proofs_
