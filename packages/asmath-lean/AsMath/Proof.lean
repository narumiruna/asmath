import AsMath.Arithmetic

open Lean Meta
namespace AsMath

private def rule? (head : Name) : MetaM (Option Rule) := do
  match head with
  | ``Nat.le_trans | ``Trans.trans => return some .transitivity
  | ``Nat.add_le_add => return some .addBoth
  | ``Nat.add_le_add_left => return some .addLeft
  | ``Nat.add_le_add_right => return some .addRight
  | _ =>
    match head, ← findModuleOf? head with
    | `le_trans, some `Mathlib.Order.Defs.PartialOrder
    | `LE.le.trans, some `Mathlib.Order.Basic => return some .transitivity
    | `add_le_add, some `Mathlib.Algebra.Order.Monoid.Unbundled.Basic => return some .addBoth
    -- Mathlib's suffix identifies the changing side, not the fixed side as in Nat.
    | `add_le_add_left, some `Mathlib.Algebra.Order.Monoid.Unbundled.Basic => return some .addRight
    | `add_le_add_right, some `Mathlib.Algebra.Order.Monoid.Unbundled.Basic => return some .addLeft
    | _, _ => return none

private def proves (rel : Expr) (goal : Inequality) (value : Expr) : MetaM Bool := do
  let .app (.app r x) y := (← inferType value).headBeta.consumeMData | return false
  return (← isDefEq r rel) && (← operand? x) == some goal.1 && (← operand? y) == some goal.2

private def byRefl (rel : Expr) (k : Operand) (h : Expr) : MetaM Bool := do
  let some head := h.consumeMData.getAppFn.constName? | return false
  unless head == ``Nat.le_refl ||
      (head == `le_refl && (← findModuleOf? head) == some `Mathlib.Order.Defs.PartialOrder) do
    return false
  proves rel (k, k) h

private def derive? (depth : Nat) (rel : Expr) (goal : Inequality) (value : Expr) :
    StateT Nat MetaM (Option Proof) := do
  let value := value.consumeMData.headBeta.consumeMData
  match value with
  | .fvar id =>
    let some name := (← getLCtx).getRoundtrippingUserName? id | return none
    unless ← proves rel goal value do return none
    return some (.assumption name.toString goal)
  | _ =>
    let some head := value.getAppFn.constName? | return none
    let depth + 1 := depth | return none
    let remaining ← get
    if remaining == 0 then return none
    set (remaining - 1)
    unless ← proves rel goal value do return none
    let derive := derive? depth rel
    if head == ``Decidable.byContradiction && (← isDefEq rel (mkConst ``Nat.le)) then
      return ← explainArithmetic? derive goal value
    let some rule ← rule? head | do
      let some body ← theoremBody? value | return none
      let some proof ← derive goal (← zetaReduce body (beta := false)) | return none
      return some (.reference (privateToUserName head).toString goal proof)
    let .app (.app f first) second := value | return none
    if let .transitivity := rule then
      -- These rules end in a, b, c, hab, hbc after their implicit parameters.
      let #[_, b, _] := f.getAppRevArgs.extract 0 3 | return none
      let some mid ← operand? b | return none
      let some ab ← derive (goal.1, mid) first | return none
      let some bc ← derive (mid, goal.2) second | return none
      return some (.step rule goal #[ab, bc])
    unless ← isDefEq rel (mkConst ``Nat.le) do return none
    let (.add a c, .add b d) := goal | return none
    if let .addBoth := rule then
      -- Only collapse a reflexive branch when the proof actually uses reflexivity.
      if a == b && (← byRefl rel a first) then
        let some cd ← derive (c, d) second | return none
        return some (.step .addLeft goal #[cd])
      let some ab ← derive (a, b) first | return none
      if c == d && (← byRefl rel c second) then
        return some (.step .addRight goal #[ab])
      let some cd ← derive (c, d) second | return none
      return some (.step rule goal #[ab, cd])
    let (fixed, changing) := if rule matches .addLeft then ((a, b), (c, d)) else ((c, d), (a, b))
    unless fixed.1 == fixed.2 && (← operand? second) == some fixed.1 do return none
    let some h ← derive changing first | return none
    return some (.step rule goal #[h])

def explainLe? (rel : Expr) (goal : Inequality) (value : Expr) : MetaM (Option Proof) := do
  -- A reused 'have' can expand into many copies of the same subtree.
  let expanded ← zetaReduce value (beta := false)
  let limit := 64
  (derive? limit rel goal expanded).run' limit

end AsMath
