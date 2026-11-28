import Wow.Statements
import Lean

open Lean Elab Command in
/-- Fails if a named statement rests on an axiom outside the permitted ones. -/
elab "#statements_rest_only_on_permitted_axioms " ids:ident* : command => do
  let permitted := [``propext, ``Quot.sound, ``Classical.choice]
  let mut bad : Array String := #[]
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    for a in (← Lean.collectAxioms n) do
      unless permitted.contains a do bad := bad.push s!"{n} rests on {a}"
  unless bad.isEmpty do throwError "{bad.size} statements cannot be answered:\n{"\n".intercalate bad.toList}"
  logInfo m!"{ids.size} statements rest only on the permitted axioms"

#statements_rest_only_on_permitted_axioms
  WowGoal.c40.Statement
  WowGoal.c72.Statement
  WowGoal.c84.Statement
  WowGoal.c133.Statement
  WowGoal.c189.Statement
  WowGoal.c199.Statement
  WowGoal.c372.Statement
  WowGoal.c372_variants_two_paths.Statement
  WowGoal.c372_variants_regularized.Statement
