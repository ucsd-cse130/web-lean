import Lectures.Check   -- `#check_prop`: random testing with Plausible
import LiquidLean

/-
  Lecture: Functional Programming in Lean — Basics (Week 1)

  Snippets shown on the slides are delimited by

      -- ANCHOR: name
      ...
      -- ANCHOR_END: name

  and included in `content/lectures/01-basics.typ` via `#snippet("Basics", "name")`.
  Order in this file does not matter for the slides (e.g. tests can be shown
  before the code even though Lean needs the definition first).

  Quiz and exercise answers are written as `/-?-/answer/-?-/`: Lean checks the
  real answer, and the slide shows `???` in its place.
-/

namespace Basics

/-! ## Calculation -/

-- ANCHOR: calc
#eval (1 + 3) * (4 + 5)      -- 36
-- ANCHOR_END: calc

/-! ## Abstraction via pattern recognition -/

namespace Lam
-- ANCHOR: pat-fun
def pat := fun (x y z : Int) => x * (y + z)
-- ANCHOR_END: pat-fun
end Lam

-- ANCHOR: pat-def
def pat (x y z : Int) : Int := x * (y + z)
-- ANCHOR_END: pat-def

/-! ## Ill-typed expressions are rejected -/

set_option pp.mvars false in
/--
error: Function expected at
  1
but this term has type
  ?_

Note: Expected a function because this term is being applied to the argument
  0
-/
#guard_msgs in
-- ANCHOR: weirdo
def weirdo := 1 0     -- rejected by Lean
-- ANCHOR_END: weirdo

/-! ## Interacting with Lean -/

-- ANCHOR: commands
#check 31 * (42 + 56)        -- Nat
#eval  31 * (42 + 56)        -- 3038
#check pat                   -- pat (x y z : Int) : Int
#reduce pat 31 42 56         -- 3038
-- ANCHOR_END: commands

/-! ## A Lean source file -/

namespace Shape
variable (type₁ type₂ : Type) (expr₁ : type₁) (expr₂ : type₂)
-- ANCHOR: source-file
def x₁ : type₁ := expr₁

def x₂ : type₂ := expr₂
-- ANCHOR_END: source-file
end Shape

/-! ## Basic types -/

-- ANCHOR: basic-types
def ex1 : Int    := 31 * (42 + 56)   -- this is a comment
def ex2 : Float  := 3 * (4.2 + 5.6)  -- arithmetic operators are "overloaded"
def ex3 : Char   := 'a'              -- 'a', 'b', 'c', etc. are `Char` values
def ex4 : Bool   := true             -- true, false are the `Bool` values
def ex5 : String := "cat"
def ex6 : Nat    := 42               -- natural numbers: 0, 1, 2, ...
-- ANCHOR_END: basic-types

/-! ## QUIZ: Nat subtraction -/

-- ANCHOR: quiz-nat
#eval (3 - 5 : Nat)
-- ANCHOR_END: quiz-nat
#guard (3 - 5 : Nat) == 0

/-! ## QUIZ: basic operations -/

namespace QuizIf
-- ANCHOR: quiz-if
def ex6 : Int  := 4 + 5
def ex7 : Int  := 4 * 5
def ex8 : Bool := 5 > 4

def quiz : /-?-/Int/-?-/ := if ex8 then ex6 else ex7
-- ANCHOR_END: quiz-if
#guard quiz == 9
end QuizIf

/-! ## Function types -/

namespace Lam
-- ANCHOR: isPos-fun
def isPos : Int → Bool := fun n => n > 0
-- ANCHOR_END: isPos-fun
end Lam

-- ANCHOR: isPos-def
def isPos (n : Int) : Bool := n > 0
-- ANCHOR_END: isPos-def

namespace Oops
/-- error: Unknown identifier `x` -/
#guard_msgs in
-- ANCHOR: isPos-oops
def isPos (n : Int) : Bool := x > 0
-- ANCHOR_END: isPos-oops
end Oops

/-! ## Multiple argument functions -/

namespace Lam
-- ANCHOR: pat-fun-typed
def pat' : Int → Int → Int → Int := fun x y z => x * (y + z)
-- ANCHOR_END: pat-fun-typed
end Lam

/-! ## QUIZ: function types -/

namespace QuizFun
-- ANCHOR: quiz-fun
def quiz : /-?-/Int → Int → Bool/-?-/ := fun x y => (x + y) > 0
-- ANCHOR_END: quiz-fun
end QuizFun

/-! ## Function calls -/

-- ANCHOR: calls
#eval isPos 12          -- true
#eval isPos (0 - 5)     -- false
-- ANCHOR_END: calls

-- ANCHOR: calls-multi
#eval pat 31 42 56      -- 3038
-- ANCHOR_END: calls-multi

/-! ## Tests: examples before code -/

-- ANCHOR: tests
#guard isPos 12                 -- run the test: fails unless `true`
#guard isPos (0 - 5) == false
#guard pat 31 42 56 == 3038     -- toggle to 3039?
-- ANCHOR_END: tests

/-! ## EXERCISE: myMax -/

-- ANCHOR: myMax
def myMax (x y : Int) : Int :=
  /-?-/if x ≥ y then x else y/-?-/
-- ANCHOR_END: myMax

-- ANCHOR: myMax-tests
#guard myMax 10 20 == 20
#guard myMax 100 5 == 100
-- ANCHOR_END: myMax-tests

rspec myMax.ge : (x : Int) -> (y:Int) -> {v: Int // v >= x ∧ v >= y }
  := by liquid

rspec myMax.bad : (x : Int) -> (y:Int) -> {v: Int // v >= 100 }

/--
error:
===================
Found a counter-example!
x := 0
y := 0
issue: 100 ≤ 0 does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: myMax-rspec-bad-check
#check_prop myMax.bad
-- ANCHOR_END: myMax-rspec-bad-check



/-! ### Properties of myMax, checked on random inputs by Plausible

  `#check_prop P` (see Check.lean) tries ~100 random inputs: it reports
  "Unable to find a counter-example" if `P` held on all of them, and fails
  the build (like a failing `#guard`) if it finds an input where `P` is false.
-/

-- ANCHOR: myMax-props
-- the result is at least as big as each input
def myMax_ge : Prop := ∀ x y : Int, myMax x y ≥ x ∧ myMax x y ≥ y

-- the result is one of the two inputs
def myMax_either : Prop := ∀ x y : Int, myMax x y = x ∨ myMax x y = y

-- the order of the inputs does not matter
def myMax_comm : Prop := ∀ x y : Int, myMax x y = myMax y x

-- the max of a number with itself is that number
def myMax_self : Prop := ∀ x : Int, myMax x x = x
-- ANCHOR_END: myMax-props

rspec myMax.self : (x : Int) -> (y: Int) -> {v: Int // x = y -> v = x }
  := by liquid

-- ANCHOR: myMax-check
#check_prop myMax_ge          -- Unable to find a counter-example
#check_prop myMax_either      -- Unable to find a counter-example
#check_prop myMax_comm        -- Unable to find a counter-example
#check_prop myMax_self        -- Unable to find a counter-example
-- ANCHOR_END: myMax-check


-- ANCHOR: myMax-proof
theorem MyMax_ge : myMax_ge := by
  unfold myMax_ge; grind [myMax]

theorem MyMax_either : myMax_either := by
  unfold myMax_either; grind [myMax]

theorem MyMax_comm : myMax_comm := by
  unfold myMax_comm; grind [myMax]

theorem MyMax_self : myMax_self := by
  intro x
  calc myMax x x
      = (if x ≥ x then x else x) := by grind [myMax]
    _ = x                        := by grind
-- ANCHOR_END: myMax-proof

-- A *wrong* property: Plausible finds (and reports) a counter-example.
-- (`randomSeed` fixes the random inputs so the message below is stable.)
-- ANCHOR: myMax-bad-prop
def myMax_left : Prop := ∀ x y : Int, myMax x y = x
-- ANCHOR_END: myMax-bad-prop

/--
error:
===================
Found a counter-example!
x := 1
y := 2
issue: 2 = 1 does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: myMax-bad-check
#check_prop myMax_left {randomSeed := some 42}
-- ANCHOR_END: myMax-bad-check

/-! ## EXERCISE: abs — the first specification -/

-- ANCHOR: abs-type
def abs (x : Int) : Int := /-?-/if x < 0 then -x else x/-?-/
-- ANCHOR_END: abs-type

-- ANCHOR: abs-tests
#guard abs (-3) == 3
#guard abs 0 == 0
#guard abs 5 == 5
-- ANCHOR_END: abs-tests

/-! ### QUIZ: which of these props about abs is FALSE? (answer: abs_add) -/

-- ANCHOR: abs-props
def abs_nonneg : Prop := ∀ x : Int, abs x ≥ 0                         -- A

def abs_neg    : Prop := ∀ x : Int, abs (-x) = abs x                  -- B

def abs_add    : Prop := ∀ x y : Int, abs (x + y) = abs x + abs y     -- C

def abs_abs    : Prop := ∀ x : Int, abs (abs x) = abs x               -- D

def abs_ge     : Prop := ∀ x : Int, abs x ≥ x                         -- E
-- ANCHOR_END: abs-props

-- ANCHOR: abs-check
#check_prop abs_nonneg        -- Unable to find a counter-example
#check_prop abs_neg           -- Unable to find a counter-example
#check_prop abs_abs           -- Unable to find a counter-example
#check_prop abs_ge            -- Unable to find a counter-example
-- ANCHOR_END: abs-check

/--
error:
===================
Found a counter-example!
x := 1
y := -1
issue: 0 = 2 does not hold
(3 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: abs-bad-check
#check_prop abs_add {randomSeed := some 42}
-- ANCHOR_END: abs-bad-check

-- ANCHOR: abs-proof
theorem Abs_nonneg : abs_nonneg := by
  unfold abs_nonneg; grind [abs]

theorem Abs_neg : abs_neg := by
  unfold abs_neg; grind [abs]

theorem Abs_abs : abs_abs := by
  unfold abs_abs; grind [abs]

theorem Abs_ge : abs_ge := by
  unfold abs_ge; grind [abs]
-- ANCHOR_END: abs-proof

/-! ## Test vs Prop -/

-- ANCHOR: test-vs-prop
#eval abs 5 ≥ 0                 -- a Bool: *single* input ...
#guard (abs 5 ≥ 0) == true      -- ... that evaluates to `true`
#check ∀ x : Int, abs x ≥ 0     -- a Prop: *infinite* inputs
-- ANCHOR_END: test-vs-prop

/-- error: failed to synthesize
  Decidable (∀ (x : Int), abs x ≥ 0)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
-- ANCHOR: prop-no-eval
#eval ∀ x : Int, abs x ≥ 0      -- error: cannot run infinitely many tests!
-- ANCHOR_END: prop-no-eval

/-! ## How to return multiple outputs? -/

-- ANCHOR: digits
def digits (n : Nat) : Nat × Nat := /-?-/(n / 10, n % 10)/-?-/

#eval digits 47              -- (4, 7)
-- ANCHOR_END: digits

-- ANCHOR: digits-tests
#guard digits 47 == (4, 7)
#guard digits 90 == (9, 0)
-- ANCHOR_END: digits-tests

-- ANCHOR: digits-ok-prop
-- putting the two digits back together gives the original number
def digits_ok : Prop :=
  ∀ n : Nat, let ds := digits n; ds.1 * 10 + ds.2 = n

rspec digits.ok : (n : Nat) -> {ds : Nat × Nat // ds.1 * 10 + ds.2 = n }
  := by liquid

#check_prop digits_ok
-- ANCHOR_END: digits-ok-prop


-- ANCHOR: digits-ok-proof
theorem Digits_ok : digits_ok := by
  unfold digits_ok; grind [digits]
-- ANCHOR_END: digits-ok-proof
/-! ## Tuples -/

-- ANCHOR: tuples
def tup1 : /-?-/Char × Nat/-?-/ := ('a', 5)

def tup2 : Char × Float × Nat := ('a', 5.2, 7)
-- ANCHOR_END: tuples

/-! ## QUIZ: nested tuples -/

-- ANCHOR: quiz-tup
def tup3 : /-?-/(Nat × Float) × Bool/-?-/ := ((7, 5.2), true)
-- ANCHOR_END: quiz-tup

-- ANCHOR: tup-nest
#guard (7, 5.2, true) == (7, (5.2, true))
-- ANCHOR_END: tup-nest

/-! ## Extracting values from tuples -/

-- ANCHOR: tup-proj
#eval tup2.1        -- 'a'
#eval tup2.2        -- (5.2, 7)
#eval tup2.2.1      -- 5.2
-- ANCHOR_END: tup-proj

/-! ## QUIZ: snd3 -/

-- ANCHOR: quiz-snd3
def snd3 (t : α × β × γ) : β := t.2.1

#guard tup2 == ('a', 5.2, 7)

def quiz := snd3 tup2
-- ANCHOR_END: quiz-snd3
#guard quiz == 5.2

/-! ## EXERCISE: swap — a round-trip property -/

-- ANCHOR: swap
def swap (p : α × β) : β × α := /-?-/(p.2, p.1)/-?-/
-- ANCHOR_END: swap

-- ANCHOR: swap-tests
#guard swap (1, "one") == ("one", 1)
#guard swap ('a', true) == (true, 'a')
-- ANCHOR_END: swap-tests

-- ANCHOR: swap-spec
def swap_swap : Prop := ∀ (p : Int × String), swap (swap p) = p
-- ANCHOR_END: swap-spec

/-! ## EXERCISE: clamp — nested if -/

-- ANCHOR: clamp
def clamp (lo hi x : Int) : Int :=
  /-?-/if x < lo then lo else if x > hi then hi else x/-?-/
-- ANCHOR_END: clamp

-- ANCHOR: clamp-tests
#guard clamp 0 10 (-5) == 0
#guard clamp 0 10 3    == 3
#guard clamp 0 10 8    == 8
#guard clamp 0 10 15   == 10
-- ANCHOR_END: clamp-tests

-- ANCHOR: clamp-spec
def clamp_between : Prop :=
  /-?-/∀ lo hi x, lo ≤ hi → lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi/-?-/
-- ANCHOR_END: clamp-spec

/-! ## EXERCISE: isLeapYear — why one example is not enough -/

-- ANCHOR: leap
def isLeapYear (y : Nat) : Bool :=
  /-?-/y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)/-?-/
-- ANCHOR_END: leap

-- ANCHOR: leap-tests
#guard isLeapYear 2023 == false    -- not divisible by 4
#guard isLeapYear 2024 == true     -- div-by 4
#guard isLeapYear 1900 == false    -- but not div-by 100 ...
#guard isLeapYear 2000 == true     -- unless div-by 400 ...
-- ANCHOR_END: leap-tests

/-! ## EXERCISE: quadrant — boundary examples -/

-- ANCHOR: quadrant
def quadrant (x y : Int) : Nat :=
  /-?-/if x == 0 || y == 0 then 0
  else if x > 0 then (if y > 0 then 1 else 4)
  else (if y > 0 then 2 else 3)/-?-/
-- ANCHOR_END: quadrant

-- ANCHOR: quadrant-tests
#guard quadrant 3 4      == 1
#guard quadrant (-3) 4   == 2
#guard quadrant (-3) (-4) == 3
#guard quadrant 3 (-4)   == 4
#guard quadrant 0 4      == 0      -- on an axis
#guard quadrant 3 0      == 0      -- on an axis
-- ANCHOR_END: quadrant-tests

end Basics
