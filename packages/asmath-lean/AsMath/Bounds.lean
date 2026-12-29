import AsMath.Extremum
import AsMath.Operand

open Lean Meta
namespace AsMath

private def Extremum.preorder (e : Extremum) : Expr :=
  mkApp2 (mkConst `PartialOrder.toPreorder [e.level]) e.carrier (e.atOrder `LinearOrder.toPartialOrder)

private def Extremum.relation (e : Extremum) (strict : Bool) : Expr :=
  let projection := if strict then `Preorder.toLT else `Preorder.toLE
  mkApp2 (mkConst projection [e.level]) e.carrier e.preorder

private structure Bound where
  e : Extremum
  left : Expr
  right : Expr
  selected : Expr
  value : Expr
  endpoint : Expr
  hyp : Expr

private def Bound.comparison (b : Bound) : Name :=
  if b.e.isMax then (if b.selected == b.left then `le_max_left else `le_max_right)
  else (if b.selected == b.left then `min_le_left else `min_le_right)

private def Bound.witness (b : Bound) : Expr :=
  mkApp2 (b.e.atOrder b.comparison) b.left b.right

-- From a bound on the extremum to a bound on either argument.
private def componentProof? (b : Bound) (body : Expr) : MetaM (Option Json) := do
  let some trans := body.getAppFn.constName? | return none
  unless (trans == `le_trans || trans == `ge_trans) &&
      (← findModuleOf? trans) == some `Mathlib.Order.Defs.PartialOrder do return none
  let #[α, preorder, first, mid, last, p, q] := body.getAppArgs | return none
  unless α == b.e.carrier && (← isDefEq preorder b.e.preorder) && (← isDefEq mid b.value) do
    return none
  -- A generated minimum proof often uses ge_trans. Keep the actual premise order.
  let lemmaFirst := b.e.isMax == (trans == `le_trans)
  let (x, y, witness, given) := if lemmaFirst then (first, last, p, q) else (last, first, q, p)
  unless x == b.selected && y == b.endpoint && given.consumeMData == b.hyp &&
      witness.consumeMData == b.witness do return none
  let fact := Json.mkObj [("lemma", toJson b.comparison.toString)]
  let hyp := Json.mkObj [("hypothesis", toJson 5)]
  let premises := if lemmaFirst then #[fact, hyp] else #[hyp, fact]
  return some (Json.mkObj [("rule", toJson "transitivity"), ("theorem", toJson trans.toString),
    ("premises", Json.arr premises)])

private def strictProof? (b : Bound) (body : Expr) : MetaM (Option Json) := do
  let trans := if b.e.isMax then `LT.lt.trans_le else `LT.lt.trans_le'
  unless body.isAppOfArity trans 7 && (← findModuleOf? trans) == some `Mathlib.Order.Basic do
    return none
  let #[α, preorder, x, y, z, h, witness] := body.getAppArgs | return none
  unless α == b.e.carrier && (← isDefEq preorder b.e.preorder) && x == b.endpoint &&
      y == b.selected && (← isDefEq z b.value) && h.consumeMData == b.hyp &&
      witness.consumeMData == b.witness do return none
  let premises := Json.arr #[Json.mkObj [("hypothesis", toJson 5)],
    Json.mkObj [("lemma", toJson b.comparison.toString)]]
  return some (Json.mkObj [("rule", toJson "strictTransitivity"), ("theorem", toJson trans.toString),
    ("premises", premises)])

-- The cited lattice theorem can be opaque. Check its application, then check
-- the intermediate comparison independently rather than attributing it to the author.
private def latticeProof? (b : Bound) (body goal : Expr) : MetaM (Option Json) := do
  let left := b.selected == b.left
  let law := if b.e.isMax then (if left then `le_sup_of_le_left else `le_sup_of_le_right)
    else (if left then `inf_le_of_left_le else `inf_le_of_right_le)
  unless body.isAppOfArity law 6 && (← findModuleOf? law) == some `Mathlib.Order.Defs.Lattice do
    return none
  let #[α, _, x, y, z, h] := body.getAppArgs | return none
  unless α == b.e.carrier && x == b.left && y == b.right && z == b.endpoint &&
      h.consumeMData == b.hyp do return none
  let env ← getEnv
  let ctx ← getLCtx
  let .ok implication := Kernel.check env ctx body.appFn! | return none
  unless ← isDefEq implication (← mkArrow (← inferType b.hyp) goal) do return none
  let .ok fact := Kernel.check env ctx b.witness | return none
  let (lo, hi) := if b.e.isMax then (b.selected, b.value) else (b.value, b.selected)
  unless ← isDefEq fact (mkApp4 (mkConst ``LE.le [b.e.level]) α (b.e.relation false) lo hi) do
    return none
  return some (Json.mkObj [("rule", toJson "latticeBound"), ("lemma", toJson law.toString),
    ("hypothesis", toJson 5), ("comparison", toJson b.comparison.toString)])

def orderBound? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  unless thm.type.getForallArity == 6 do return none
  let strict := thm.type.getForallBody.consumeMData.isAppOfArity ``LT.lt 4
  let rel := if strict then ``LT.lt else ``LE.le
  unless thm.type.getForallBody.consumeMData.isAppOfArity rel 4 do return none
  forallTelescope thm.type fun vars goal => do
    let #[α, ord, x, y, z, h] := vars | return none
    let premise := (← inferType h).consumeMData
    unless premise.isAppOfArity rel 4 do return none
    let #[dom, cmp, lhs, rhs] := goal.consumeMData.getAppArgs | return none
    let #[domain, hypCmp, lo, hi] := premise.getAppArgs | return none
    unless dom == α && domain == α do return none
    let some (inGoal, value, bound, selected, endpoint) :=
      (if rhs.isAppOfArity ``Max.max 4 then some (true, rhs, lhs, hi, lo)
       else if lhs.isAppOfArity ``Min.min 4 then some (true, lhs, rhs, lo, hi)
       else if !strict && lo.isAppOfArity ``Max.max 4 then some (false, lo, hi, lhs, rhs)
       else if !strict && hi.isAppOfArity ``Min.min 4 then some (false, hi, lo, rhs, lhs)
       else none) | return none
    let .app (.app op a) b := value | return none
    let elements := #[x, y, z]
    unless elements.all (#[a, b, bound].contains ·) && endpoint == bound &&
        (selected == a || selected == b) do return none
    -- A bare inequality would hide a conflicting operation or a reversed order.
    let unsupported := some (toJson ({ name := thm.name.toString, kind := .unsupported } : Conclusion))
    let some e ← extremum? α ord op | return unsupported
    let order := e.relation strict
    unless (← isDefEq cmp order) && (← isDefEq hypCmp order) do return unsupported
    let mut binders := orderBinders
    for v in elements do
      unless (← inferType v) == α do return unsupported
      let some name ← binderName? v | return unsupported
      if name == "max" || name == "min" then return unsupported
      binders := binders.push (Json.mkObj [("kind", toJson "element"), ("domain", toJson 0),
        ("name", toJson name)])
    let id := fun v => toJson (vars.idxOf v)
    let operation := [("op", toJson e.symbol), ("order", toJson 1), ("operands", Json.arr #[id a, id b])]
    let name := ("name", toJson thm.name.toString)
    let row := if inGoal then
        let relation := ("relation", toJson (if strict then "lt" else "le"))
        let hyp := Json.mkObj [("kind", toJson "comparison"), ("order", toJson 1), relation,
          ("args", Json.arr #[id lo, id hi])]
        let fn := Json.mkObj operation
        let args := if e.isMax then #[id bound, fn] else #[fn, id bound]
        [name, ("kind", toJson "extremumBound"), ("binders", Json.arr (binders.push hyp)),
          relation, ("args", Json.arr args)]
      else
        let hyp := Json.mkObj (("kind", toJson "bound") :: ("bound", id bound) :: operation)
        [name, ("kind", toJson "orderBound"), ("binders", Json.arr (binders.push hyp)),
          ("args", Json.arr #[id lhs, id rhs])]
    if incomplete then return some (Json.mkObj row)
    let chain : Bound := ⟨e, a, b, selected, value, endpoint, h⟩
    unless fromLinearOrder (← getEnv) chain.comparison do return some (Json.mkObj row)
    let body := (thm.value.beta vars).consumeMData
    let proof? ← if !inGoal then componentProof? chain body
      else if strict then strictProof? chain body
      else latticeProof? chain body goal
    return some (Json.mkObj (match proof? with | some p => ("proof", p) :: row | none => row))

end AsMath
