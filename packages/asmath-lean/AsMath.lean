import AsMath.Order
import AsMath.Minimum

open Lean

def AsMath.analyze (thm : TheoremVal) : MetaM Json := do
  let row ← AsMath.conclusion thm
  if let .unsupported := row.kind then
    if let some equality ← AsMath.minimumEquality? thm then return equality
  return toJson row
