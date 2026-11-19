import Plausible

/-!
  `#check_prop name` runs Plausible (random testing) on a *named* property

      def myMax_comm : Prop := ∀ x y : Int, myMax x y = myMax y x
      #check_prop myMax_comm

  Plausible's own `#test` / `Testable.check` only work on a `∀ ...` written out
  in place: they cannot see the quantifiers inside a definition. So we unfold
  the definition first and hand its body to `Testable.check`.

  An optional configuration can follow, e.g.
      #check_prop myMax_bad {randomSeed := some 42}
-/

open Lean Elab Command Plausible

elab "#check_prop " n:ident cfg:(ppSpace term:max)? : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let some body := (← getEnv).find? name |>.bind (·.value?)
    | throwError "#check_prop: `{name}` is not a definition"
  let prop ← liftTermElabM <| withOptions (pp.fullNames.set · true) do
    PrettyPrinter.delab body
  let cfg ← match cfg with
    | some c => pure c
    | none   => `({})
  elabCommand (← `(#eval Testable.check $prop $cfg))
