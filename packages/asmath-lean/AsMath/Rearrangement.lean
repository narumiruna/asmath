import AsMath.Extremum

open Lean Meta
namespace AsMath

private def rearrangementProof? (e : Extremum) (a b c rhs goal body : Expr) (vars : Array Expr) :
    MetaM (Option Json) := do
  let (assoc, comm) := if e.isMax then (`max_assoc, `max_comm) else (`min_assoc, `min_comm)
  let env ← getEnv
  unless fromLinearOrder env assoc && fromLinearOrder env comm do return none
  let α := e.carrier
  let u := e.level.succ
  -- The imported laws use the direct projection, even when the statement goes via a lattice.
  let inst := e.atOrder (if e.isMax then `LinearOrder.toMax else `LinearOrder.toMin)
  let op := mkApp2 (mkConst (if e.isMax then ``Max.max else ``Min.min) [e.level]) α inst
  let pair := mkApp2 op
  let target := fun x => mkApp3 (mkConst ``Eq [u]) α x rhs
  let whole := mkLambda `x .default α (target (mkBVar 0))
  let inner := mkLambda `x .default α (target (pair a (mkBVar 0)))
  -- Match the complete rw spine by syntax, including the position of each rewrite.
  let step := fun before after x y motive law rest =>
    let lifted := mkApp6 (mkConst ``congrArg [u, 1]) α (mkSort 0) x y motive law
    let eq := mkApp3 (mkConst ``Eq [1]) (mkSort 0) before after
    let witness := mkApp2 (mkConst ``id [0]) eq lifted
    mkApp4 (mkConst ``Eq.mpr [0]) before after witness rest
  let lhs := pair (pair a b) c
  let first := pair a (pair b c)
  let second := pair a (pair c b)
  let last := pair (pair a c) b
  let forward := mkApp3 (e.atOrder assoc) a b c
  let swap := mkApp2 (e.atOrder comm) b c
  let backward := mkApp4 (mkConst ``Eq.symm [u]) α last second (mkApp3 (e.atOrder assoc) a c b)
  let expected := step goal (target first) lhs first whole forward <|
    step (target first) (target second) (pair b c) (pair c b) inner swap <|
    step (target second) (target last) second last whole backward <|
    mkApp2 (mkConst ``Eq.refl [u]) α last
  unless body == expected do return none
  let ctx ← getLCtx
  let .ok type := Kernel.check env ctx body | return none
  unless Kernel.isDefEqGuarded env ctx type goal do return none
  let citation := fun (law : Name) (args : Array Expr) =>
    [("lemma", toJson law.toString), ("arguments", toJson (args.map (vars.idxOf ·)))]
  let steps := Json.arr #[Json.mkObj (citation assoc #[a, b, c]), Json.mkObj (citation comm #[b, c]),
    Json.mkObj (("reverse", toJson true) :: citation assoc #[a, c, b])]
  return some (Json.mkObj [("rule", toJson "rewrite"), ("steps", steps)])

def extremumRearrangement? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  unless thm.type.getForallArity == 5 && thm.type.getForallBody.consumeMData.isAppOfArity ``Eq 3 do
    return none
  forallTelescope thm.type fun vars goal => do
    let #[α, ord, x, y, z] := vars | return none
    let goal := goal.consumeMData
    let_expr Eq domain lhs rhs := goal | return none
    let .app (.app f (.app (.app g a) b)) c := lhs | return none
    let .app (.app h (.app (.app k a') c')) b' := rhs | return none
    let elements := #[x, y, z]
    unless domain == α && #[a, b, c] == #[a', b', c'] && elements.all (#[a, b, c].contains ·) do
      return none
    let some e ← extremum? α ord f | return none
    for op in #[g, h, k] do
      let some other ← extremum? α ord op | return none
      unless e.isMax == other.isMax do return none
    let some binders ← e.elementBinders? elements | return none
    let term := fun p q => Json.mkObj [("op", toJson e.symbol), ("order", toJson 1),
      ("operands", Json.arr #[p, q])]
    let id := fun t => toJson (vars.idxOf t)
    let side := fun p q => term (term (id a) (id p)) (id q)
    let row := [("name", toJson thm.name.toString), ("kind", toJson "extremumRearrangement"),
      ("binders", Json.arr binders), ("args", Json.arr #[side b c, side c b])]
    if incomplete then return some (Json.mkObj row)
    let body := (thm.value.beta vars).consumeMData
    let proof? ← rearrangementProof? e a b c rhs goal body vars
    return some (Json.mkObj (match proof? with | some p => ("proof", p) :: row | none => row))

end AsMath
