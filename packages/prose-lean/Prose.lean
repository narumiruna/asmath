import Prose.Order
import Prose.Minimum
import Prose.Idempotence
import Prose.Bounds
import Prose.Monotonicity
import Prose.Comparison
import Prose.Distribution
import Prose.Cases
import Prose.Rearrangement
import Prose.Map
import Prose.ErrorBound

open Lean

structure Prose.Analysis where
  conclusion : Json
  incomplete : Bool

def Prose.analyze (thm : TheoremVal) : MetaM Prose.Analysis := do
  -- Check local dependencies before substitution can erase an unused proof argument.
  let deps ← collectAxiomsCore thm.name (localOnly := true)
  let incomplete := deps.axioms.contains ``sorryAx
  if let some bound ← Prose.orderBound? thm incomplete then
    return ⟨bound, incomplete⟩
  if let some monotone ← Prose.extremumMonotonicity? thm incomplete then
    return ⟨monotone, incomplete⟩
  if let some comparison ← Prose.extremumComparison? thm incomplete then
    return ⟨comparison, incomplete⟩
  if let some distribution ← Prose.extremumDistribution? thm incomplete then
    return ⟨distribution, incomplete⟩
  if let some cases ← Prose.extremumCases? thm incomplete then
    return ⟨cases, incomplete⟩
  if let some rearrangement ← Prose.extremumRearrangement? thm incomplete then
    return ⟨rearrangement, incomplete⟩
  if let some mapped ← Prose.extremumMap? thm incomplete then
    return ⟨mapped, incomplete⟩
  if let some bound ← Prose.errorBound? thm incomplete then
    return ⟨bound, incomplete⟩
  let row ← Prose.conclusion thm incomplete
  if let .unsupported := row.kind then
    if let some equality ← Prose.minimumEquality? thm incomplete then
      return ⟨equality, incomplete⟩
    if let some law ← Prose.orderIdempotence? thm incomplete then
      return ⟨law, incomplete⟩
  return ⟨toJson row, incomplete⟩
