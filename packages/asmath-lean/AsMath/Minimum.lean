import Lean

open Lean Meta
namespace AsMath

private def real := mkConst `Real

-- Check the actual projections, not equality of proofs of the same proposition.
private def comparison (p f x y hx hy : Expr) : MetaM Bool := do
  let p := p.consumeMData
  unless p.isAppOfArity ``And.right 5 do return false
  let #[_, _, minimum, point, feasible] := p.getAppArgs | return false
  let feasible := feasible.consumeMData
  unless minimum == hx && point == y && feasible.isAppOfArity ``And.left 3 &&
      feasible.appArg! == hy do return false
  isDefEq (← inferType p) (mkApp4 (mkConst ``LE.le [0]) real (mkConst `Real.instLE)
    (mkApp f x) (mkApp f y))

private def antisymmetry (body f x y hx hy : Expr) : MetaM Bool := do
  unless body.isAppOfArity `le_antisymm 6 &&
      (← findModuleOf? `le_antisymm) == some `Mathlib.Order.Defs.PartialOrder do return false
  let #[_, order, a, b, p, q] := body.getAppArgs | return false
  return a == mkApp f x && b == mkApp f y && (← isDefEq order (mkConst `Real.partialOrder)) &&
    (← comparison p f x y hx hy) && (← comparison q f y x hy hx)

private def minimumType (u : Level) (X f s x : Expr) : Expr :=
  let mem := mkApp5 (mkConst ``Membership.mem [u, u]) X (mkApp (mkConst `Set [u]) X)
    (mkApp (mkConst `Set.instMembership [u]) X) s x
  let minimum := mkApp6 (mkConst `IsMinOn [u, 0]) X real (mkConst `Real.instPreorder) f s x
  mkApp2 (mkConst ``And) mem minimum

private def originMatches : MetaM Bool := do
  -- Most modules do not import all of these constants. Absence is a nonmatch.
  let env ← getEnv
  let origin := fun n => (env.getModuleIdxFor? n).map fun i => env.allImportedModuleNames[i.toNat]!
  return [`Real, `Real.instLE, `Real.instPreorder, `Real.partialOrder].all
      (fun n => origin n == some `Mathlib.Basic.Real.Basic) &&
    [`Set, `Set.instMembership].all (fun n => origin n == some `Mathlib.Data.Set.Defs) &&
    origin `IsMinOn == some `Mathlib.Order.Filter.Extr

private def binderName? (v : Expr) : MetaM (Option String) := do
  let some n := (← getLCtx).getRoundtrippingUserName? v.fvarId! | return none
  let name := n.toString
  let first :: tail := (name.dropPrefix "_").toString.toList | return none
  unless first.isAlpha && tail.all (fun c => c.isAlphanum || c == '_' || c == '\'') do return none
  return some name

-- The array index identifies a local binder. Display names are never used for matching.
def minimumEquality? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) :=
  forallTelescope thm.type fun vars goal => do
    unless vars.size == 7 || vars.size == 8 do return none
    let_expr Eq codomain lhs rhs := goal.consumeMData | return none
    let .app f x := lhs | return none
    let .app g y := rhs | return none
    unless f == g && x != y && f.isFVar && x.isFVar && y.isFVar && codomain == real do return none
    unless ← originMatches do return none
    let X ← inferType x
    unless X.isFVar && (← inferType y) == X && (← isDefEq (← inferType f) (← mkArrow X real)) do
      return none
    let .sort (.succ u) ← inferType X | return none
    let setType := mkApp (mkConst `Set [u]) X
    let some s ← vars.findM? (fun v => do isDefEq (← inferType v) setType) | return none
    let some hx ← vars.findM? (fun v => do isDefEq (← inferType v) (minimumType u X f s x))
      | return none
    let some hy ← vars.findM? (fun v => do isDefEq (← inferType v) (minimumType u X f s y))
      | return none
    let id := fun v => toJson (vars.idxOf v)
    let app := fun z => Json.mkObj [("fn", id f), ("point", id z)]
    let args := Json.arr #[app x, app y]
    let order := ("order", toJson "Real.le")
    let mut binders := #[]
    let mut equality := none
    for v in vars do
      let some name ← binderName? v | return none
      let binder := fun (kind : String) fields => Json.mkObj <|
        ("name", toJson name) :: ("kind", toJson kind) :: fields
      let domain := [("domain", id X)]
      if v == X then binders := binders.push (binder "type" [])
      else if v == f then binders := binders.push (binder "realFunction" domain)
      else if v == s then binders := binders.push (binder "set" domain)
      else if v == x || v == y then binders := binders.push (binder "element" domain)
      else if v == hx || v == hy then
        binders := binders.push (binder "minimum" [order, ("fn", id f), ("set", id s),
          ("point", id (if v == hx then x else y))])
      else if equality.isNone && (← isDefEq (← inferType v) goal) then
        equality := some v
        binders := binders.push (binder "equality" [("args", args)])
      else return none
    let row := [("name", toJson thm.name.toString), ("kind", toJson "minimumEquality"),
      ("args", args), ("binders", Json.arr binders)]
    let body := (thm.value.beta vars).consumeMData
    if incomplete then return some (Json.mkObj row)
    if equality == some body then
      let proof := Json.mkObj [("rule", toJson "assumption"), ("source", id body)]
      return some (Json.mkObj (("proof", proof) :: row))
    if ← antisymmetry body f x y hx hy then
      let leg := fun a b => Json.mkObj [("minimum", id a), ("feasible", id b)]
      let proof := Json.mkObj [("rule", toJson "antisymmetry"), order,
        ("premises", Json.arr #[leg hx hy, leg hy hx])]
      return some (Json.mkObj (("proof", proof) :: row))
    return some (Json.mkObj row)

end AsMath
