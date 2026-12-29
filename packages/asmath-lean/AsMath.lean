import AsMath.Order
import AsMath.Minimum
import AsMath.Idempotence
import AsMath.Bounds
import AsMath.Monotonicity

open Lean

structure AsMath.Analysis where
  conclusion : Json
  incomplete : Bool

def AsMath.analyze (thm : TheoremVal) : MetaM AsMath.Analysis := do
  -- Check local dependencies before substitution can erase an unused proof argument.
  let deps ← collectAxiomsCore thm.name (localOnly := true)
  let incomplete := deps.axioms.contains ``sorryAx
  if let some bound ← AsMath.orderBound? thm incomplete then
    return ⟨bound, incomplete⟩
  if let some monotone ← AsMath.extremumMonotonicity? thm incomplete then
    return ⟨monotone, incomplete⟩
  let row ← AsMath.conclusion thm incomplete
  if let .unsupported := row.kind then
    if let some equality ← AsMath.minimumEquality? thm incomplete then
      return ⟨equality, incomplete⟩
    if let some law ← AsMath.orderIdempotence? thm incomplete then
      return ⟨law, incomplete⟩
  return ⟨toJson row, incomplete⟩
