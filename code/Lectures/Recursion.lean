import Lectures.Check   -- `#check_prop`: random testing with Plausible

/-
  Lecture: Recursion on Nat (Week 2)

  Snippets shown on the slides are delimited by

      -- ANCHOR: name
      ...
      -- ANCHOR_END: name

  and included in `content/lectures/02-recursion.typ` via `#snippet("Recursion", "name")`.
  Code answers are written as `/-?-/answer/-?-/`: Lean checks the real answer,
  and the slide shows `???` in its place.
-/

namespace Recursion

/-! ## Termination: Lean rejects functions that may run forever -/

/--
error: fail to show termination for
  Recursion.bad
with errors
failed to infer structural recursion:
Cannot use parameter n:
  failed to eliminate recursive application
    bad (n - 1)


failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
n : Nat
⊢ n - 1 < n
-/
#guard_msgs in
-- ANCHOR: bad
def bad (n : Nat) : Nat := n + bad (n - 1)     -- no base case!
-- ANCHOR_END: bad

/-! ## EXAMPLE 1: sumTo -/

-- ANCHOR: sumTo
def sumTo (n : Nat) : Nat :=
  /-?-/if n > 0 then n + sumTo (n - 1) else 0/-?-/
-- ANCHOR_END: sumTo

-- ANCHOR: sumTo-tests
#guard sumTo 0  == 0
#guard sumTo 3  == 6           -- 3 + 2 + 1
#guard sumTo 10 == 55
-- ANCHOR_END: sumTo-tests

-- ANCHOR: sumTo-props
-- the sum is at least as big as the last number
def sumTo_ge : Prop := ∀ n : Nat, sumTo n ≥ n

-- Gauss's formula: 1 + 2 + ... + n = n * (n + 1) / 2
def sumTo_gauss : Prop := ∀ n : Nat, 2 * sumTo n = n * (n + 1)
-- ANCHOR_END: sumTo-props

-- ANCHOR: sumTo-check
#check_prop sumTo_ge          -- Unable to find a counter-example
#check_prop sumTo_gauss       -- Unable to find a counter-example
-- ANCHOR_END: sumTo-check

-- ANCHOR: sumTo-proof
theorem SumTo_ge : sumTo_ge := by
  intro n; fun_induction sumTo n <;> grind

theorem SumTo_gauss : sumTo_gauss := by
  intro n; induction n with
  | zero      => simp [sumTo]
  | succ k ih => rw [sumTo]; simp; grind
-- ANCHOR_END: sumTo-proof

/-! ## Evaluation by substitution -/

-- ANCHOR: sumTo-trace
example : sumTo 3 = 6 :=
  calc sumTo 3
      = 3 + sumTo 2               := by rw [sumTo]; rfl
    _ = 3 + (2 + sumTo 1)         := by rw [sumTo]; rfl
    _ = 3 + (2 + (1 + sumTo 0))   := by rw [sumTo]; rfl
    _ = 3 + (2 + (1 + 0))         := by rw [sumTo]; rfl
    _ = 6                         := rfl
-- ANCHOR_END: sumTo-trace

/-! ## EXAMPLE 2: fib -/

-- ANCHOR: fib
def fib (n : Nat) : Nat :=
  /-?-/if n ≤ 1 then n else fib (n - 1) + fib (n - 2)/-?-/
-- ANCHOR_END: fib

-- ANCHOR: fib-tests
#guard fib 0  == 0
#guard fib 1  == 1
#guard fib 2  == 1             -- 0 + 1
#guard fib 10 == 55
-- ANCHOR_END: fib-tests

-- ANCHOR: fib-props
-- the sequence never goes down
def fib_mono : Prop := ∀ n : Nat, fib n ≤ fib (n + 1)

-- after 0, every number is positive
def fib_pos : Prop := ∀ n : Nat, n > 0 → fib n > 0
-- ANCHOR_END: fib-props

-- `fib` takes *exponential* time, so keep the random inputs small
-- ANCHOR: fib-check
#check_prop fib_mono {maxSize := 25}   -- Unable to find a counter-example
#check_prop fib_pos  {maxSize := 25}   -- Unable to find a counter-example
-- ANCHOR_END: fib-check

-- ANCHOR: fib-proof
theorem Fib_mono : fib_mono := by
  intro n; fun_induction fib n <;> grind [fib]

theorem Fib_pos : fib_pos := by
  intro n; fun_induction fib n <;> grind [fib]
-- ANCHOR_END: fib-proof

/-! ## EXAMPLE 3: pow -/

-- ANCHOR: pow
def pow (b n : Nat) : Nat :=
  /-?-/if n > 0 then b * pow b (n - 1) else 1/-?-/
-- ANCHOR_END: pow

-- ANCHOR: pow-tests
#guard pow 2 10 == 1024
#guard pow 3 0  == 1           -- anything to the power 0 is 1
#guard pow 0 3  == 0
-- ANCHOR_END: pow-tests

-- ANCHOR: pow-props
-- a positive number to any power is positive
def pow_pos : Prop := ∀ b n : Nat, b > 0 → pow b n > 0

-- b^(m + n) = b^m * b^n
def pow_add : Prop := ∀ b m n : Nat, pow b (m + n) = pow b m * pow b n
-- ANCHOR_END: pow-props

-- ANCHOR: pow-check
#check_prop pow_pos           -- Unable to find a counter-example
#check_prop pow_add           -- Unable to find a counter-example
-- ANCHOR_END: pow-check

-- ANCHOR: pow-proof
theorem Pow_pos : pow_pos := by
  intro b n h; fun_induction pow b n <;> simp_all

theorem Pow_add : pow_add := by
  intro b m n; induction n with
  | zero      => rw [Nat.add_zero, pow.eq_1 b 0]; simp
  | succ k ih => rw [Nat.add_succ, pow.eq_1 b (m + k + 1), pow.eq_1 b (k + 1)]; simp [ih, Nat.mul_left_comm]
-- ANCHOR_END: pow-proof

end Recursion
