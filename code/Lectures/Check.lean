import Plausible
import LiquidLean.Spec

/-!
  `#check_prop name` runs Plausible (random testing) on a *named* property
  (`def : Prop`, `theorem`, or `rspec` — checked or unchecked):

      def myMax_comm : Prop := ∀ x y : Int, myMax x y = myMax y x
      #check_prop myMax_comm

      rspec myMax.ge : (x : Int) → (y : Int) → {v : Int // v ≥ x ∧ v ≥ y}
      #check_prop myMax.ge

  Plausible's own `#test` / `Testable.check` only work on a `∀ ...` written out
  in place: they cannot see the quantifiers inside a definition. So we look up
  the proposition first and hand it to `Testable.check`.

  An optional configuration can follow, e.g.
      #check_prop myMax_bad {randomSeed := some 42}
-/

open Lean Elab Command Plausible

private def lookupPropExpr (n : Ident) : CommandElabM Expr := do
  let env ← getEnv
  -- 1. Check if `n` names an `rspec` (checked or unchecked): `f.s`
  if let .str pre s := n.getId then
    if !pre.isAnonymous then
      if let some fn ← try some <$> liftCoreM (realizeGlobalConstNoOverloadWithInfo (mkIdentFrom n pre))
                       catch _ => pure none then
        if let some entry := (LiquidLean.getAllSpecs env fn).find? (·.name == Name.mkSimple s) then
          return entry.stmt
  -- 2. Otherwise fall back to a regular `def : Prop` or `theorem`
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  match env.find? name with
  | some (.thmInfo info)  => return info.type
  | some (.defnInfo info) => return info.value
  | _ => throwError "#check_prop: `{name}` is not a definition, theorem, or rspec"

elab "#check_prop " n:ident cfg:(ppSpace term:max)? : command => do
  let body ← lookupPropExpr n
  let prop ← liftTermElabM <| withOptions (pp.fullNames.set · true) do
    PrettyPrinter.delab body
  let cfg ← match cfg with
    | some c => pure c
    | none   => `({})
  elabCommand (← `(#eval Testable.check $prop $cfg))
