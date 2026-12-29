import AsMath.Extremum

open Lean Meta
namespace AsMath

private def comparisonProof? (e : Extremum) (a b body goal : Expr) (vars : Array Expr) :
    MetaM (Option Json) := do
  unless body.isAppOfArity `le_trans 7 &&
      (← findModuleOf? `le_trans) == some `Mathlib.Order.Defs.PartialOrder do return none
  let #[α, preorder, lo, mid, hi, p, q] := body.getAppArgs | return none
  let_expr LE.le _ _ lhs rhs := goal | return none
  let env ← getEnv
  let ctx ← getLCtx
  unless α == e.carrier && Kernel.isDefEqGuarded env ctx preorder e.preorder do return none
  let some (lower, upper) := (if mid == a then some (`min_le_left, `le_max_left)
    else if mid == b then some (`min_le_right, `le_max_right) else none) | return none
  unless fromLinearOrder env lower && fromLinearOrder env upper do return none
  -- Only the instance may differ by projection. Match both proof spines exactly.
  let sameCall := fun (actual expected : Expr) =>
    match actual.consumeMData, expected with
    | .app (.app (.app f i) x) y, .app (.app (.app g j) u) v =>
      f == g && x == u && y == v && Kernel.isDefEqGuarded env ctx i j
    | _, _ => false
  unless sameCall lo lhs && sameCall hi rhs && sameCall p (mkApp2 (e.atOrder lower) a b) &&
      sameCall q (mkApp2 (e.atOrder upper) a b) do return none
  let .ok type := Kernel.check env ctx body | return none
  unless Kernel.isDefEqGuarded env ctx type goal do return none
  let fact := fun (law : Name) => Json.mkObj [("lemma", toJson law.toString)]
  return some (Json.mkObj [("rule", toJson "transitivity"), ("theorem", toJson "le_trans"),
    ("via", toJson (vars.idxOf mid)), ("premises", Json.arr #[fact lower, fact upper])])

def extremumComparison? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  unless thm.type.getForallArity == 4 && thm.type.getForallBody.consumeMData.isAppOfArity ``LE.le 4 do
    return none
  forallTelescope thm.type fun vars goal => do
    let #[α, ord, x, y] := vars | return none
    let goal := goal.consumeMData
    let_expr LE.le domain cmp lhs rhs := goal | return none
    let .app (.app op a) b := lhs | return none
    let .app (.app op' c) d := rhs | return none
    unless domain == α && a == c && b == d && #[x, y].all (#[a, b].contains ·) do return none
    let some lo ← extremum? α ord op | return none
    let some hi ← extremum? α ord op' | return none
    unless !lo.isMax && hi.isMax && (← isDefEq cmp (lo.relation false)) do return none
    let some binders ← lo.elementBinders? #[x, y] | return none
    let term := fun (e : Extremum) => Json.mkObj [("op", toJson e.symbol), ("order", toJson 1),
      ("operands", toJson #[vars.idxOf a, vars.idxOf b])]
    let row := [("name", toJson thm.name.toString), ("kind", toJson "extremumComparison"),
      ("binders", Json.arr binders), ("args", Json.arr #[term lo, term hi])]
    if incomplete then return some (Json.mkObj row)
    let body := (thm.value.beta vars).consumeMData
    let proof? ← comparisonProof? lo a b body goal vars
    return some (Json.mkObj (match proof? with | some p => ("proof", p) :: row | none => row))

end AsMath
