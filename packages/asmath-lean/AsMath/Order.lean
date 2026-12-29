import AsMath.Proof

open Lean Meta
namespace AsMath

private def classify (e : Expr) : MetaM Kind := do
  let some head := e.getAppFn.constName? | return .unsupported
  let origin ← findModuleOf? head
  match head, origin, e.getAppArgs with
  | ``LE.le, _, #[α, inst, _, _] =>
    if (← isDefEq α (mkConst ``Nat)) && !(← DefEq.isInstLENat inst) then return .unsupported
    return .le
  | `IsLUB, some `Mathlib.Order.Bounds.Defs, #[_, _, _, _] => return .leastUpperBound
  | `IsGLB, some `Mathlib.Order.Bounds.Defs, #[_, _, _, _] => return .greatestLowerBound
  | `Disjoint, some `Mathlib.Order.Disjoint, #[α, _, _, a, b] =>
    -- Both sides of Mathlib's equivalence must match, including the implicit instances.
    let matches? ← observing? do
      let rule ← mkAppOptM `disjoint_iff #[some α, none, none, some a, some b]
      let meet ← mkAppM ``Min.min #[a, b]
      let bot ← mkAppOptM `Bot.bot #[some α, none]
      isDefEq (← inferType rule) (mkIff e (← mkEq meet bot))
    return if matches? == some true then .meetEqBot else .disjoint
  | _, _, _ => return .unsupported

def conclusion (thm : TheoremVal) : MetaM Conclusion := do
  let fallback : Conclusion := { name := thm.name.toString, kind := .unsupported }
  forallTelescope thm.type fun vars body => do
    let body := body.consumeMData
    let kind ← classify body
    if let .unsupported := kind then return fallback
    let .app (.app rel left) right := body | return fallback
    unless kind matches .le do
      unless left.isFVar && right.isFVar do return fallback
    let some a ← operand? left | return fallback
    let some b ← operand? right | return fallback
    let proof? ← match kind with
      | .le =>
        if thm.type.hasSorry || thm.value.hasSorry then pure none
        else explainLe? rel (a, b) (thm.value.beta vars)
      | _ => pure none
    return { fallback with kind, args := #[a, b], proof? }

end AsMath
