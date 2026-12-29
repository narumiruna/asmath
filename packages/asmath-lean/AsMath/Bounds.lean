import AsMath.Extremum
import AsMath.Operand

open Lean Meta
namespace AsMath

private def preorderOf (e : Extremum) : Expr :=
  mkApp2 (mkConst `PartialOrder.toPreorder [e.level]) e.carrier (e.atOrder `LinearOrder.toPartialOrder)

private def boundProof? (e : Extremum) (body a b selected middle bound h : Expr) : MetaM (Option Json) := do
  let some trans := body.getAppFn.constName? | return none
  unless (trans == `le_trans || trans == `ge_trans) &&
      (← findModuleOf? trans) == some `Mathlib.Order.Defs.PartialOrder do return none
  let #[α, preorder, first, mid, last, p, q] := body.getAppArgs | return none
  unless α == e.carrier && (← isDefEq preorder (preorderOf e)) && (← isDefEq mid middle) do
    return none
  -- A generated minimum proof often uses ge_trans. Keep the actual premise order.
  let lemmaFirst := e.isMax == (trans == `le_trans)
  let (x, y, witness, given) := if lemmaFirst then (first, last, p, q) else (last, first, q, p)
  unless x == selected && y == bound && given.consumeMData == h do return none
  let law := if e.isMax then
      (if selected == a then `le_max_left else `le_max_right)
    else (if selected == a then `min_le_left else `min_le_right)
  unless fromLinearOrder (← getEnv) law && witness.consumeMData == mkApp2 (e.atOrder law) a b do
    return none
  let fact := Json.mkObj [("lemma", toJson law.toString)]
  let hyp := Json.mkObj [("hypothesis", toJson 5)]
  let premises := if lemmaFirst then #[fact, hyp] else #[hyp, fact]
  return some (Json.mkObj [("rule", toJson "transitivity"), ("theorem", toJson trans.toString),
    ("premises", Json.arr premises)])

def orderBound? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  unless thm.type.getForallArity == 6 do return none
  forallTelescope thm.type fun vars goal => do
    let #[α, ord, x, y, z, h] := vars | return none
    let_expr LE.le dom cmp lhs rhs := goal.consumeMData | return none
    let_expr LE.le domain rel lo hi := (← inferType h).consumeMData | return none
    unless dom == α && domain == α do return none
    let upper := lo.isAppOfArity ``Max.max 4
    unless upper || hi.isAppOfArity ``Min.min 4 do return none
    let (middle, bound, selected, endpoint) := if upper then (lo, hi, lhs, rhs) else (hi, lo, rhs, lhs)
    let .app (.app op a) b := middle | return none
    let elements := #[x, y, z]
    unless elements.all (#[a, b, bound].contains ·) && endpoint == bound &&
        (selected == a || selected == b) do return none
    -- A bare inequality would hide a conflicting operation or a reversed order.
    let unsupported := some (toJson ({ name := thm.name.toString, kind := .unsupported } : Conclusion))
    let some e ← extremum? α ord op | return unsupported
    let order := mkApp2 (mkConst `Preorder.toLE [e.level]) α (preorderOf e)
    unless (← isDefEq cmp order) && (← isDefEq rel order) do return unsupported
    let mut binders := orderBinders
    for v in elements do
      unless (← inferType v) == α do return unsupported
      let some name ← binderName? v | return unsupported
      if name == "max" || name == "min" then return unsupported
      binders := binders.push (Json.mkObj [("kind", toJson "element"), ("domain", toJson 0),
        ("name", toJson name)])
    let id := fun v => toJson (vars.idxOf v)
    binders := binders.push (Json.mkObj [("kind", toJson "bound"), ("order", toJson 1),
      ("op", toJson e.symbol), ("operands", Json.arr #[id a, id b]), ("bound", id bound)])
    let row := [("name", toJson thm.name.toString), ("kind", toJson "orderBound"),
      ("binders", Json.arr binders), ("args", Json.arr #[id lhs, id rhs])]
    if incomplete then return some (Json.mkObj row)
    let body := (thm.value.beta vars).consumeMData
    let some proof ← boundProof? e body a b selected middle bound h | return some (Json.mkObj row)
    return some (Json.mkObj (("proof", proof) :: row))

end AsMath
