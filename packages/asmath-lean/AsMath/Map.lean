import AsMath.Extremum

open Lean Meta
namespace AsMath

private structure MapLaw where
  src : Extremum
  dst : Extremum
  f : Expr
  a : Expr
  b : Expr
  hf : Expr
  members : Array Expr

private def MapLaw.restricted (m : MapLaw) : Bool := !m.members.isEmpty
private def MapLaw.anti (m : MapLaw) : Bool := m.src.isMax != m.dst.isMax

private def MapLaw.binders? (m : MapLaw) (vars : Array Expr) : MetaM (Option (Array Json)) := do
  let α := m.src.carrier
  let β := m.dst.carrier
  let u := m.src.level
  let v := m.dst.level
  unless (← inferType m.f) == (← mkArrow α β) && (← inferType m.a) == α &&
      (← inferType m.b) == α do return none
  let typeBinder := Json.mkObj [("kind", toJson "type")]
  let order := fun (i : Nat) => Json.mkObj [("kind", toJson "linearOrder"), ("domain", toJson i)]
  let mut binders := #[typeBinder, typeBinder, order 0, order 1]
  let mut names := #["min", "max"]
  for x in vars.extract 4 (vars.idxOf m.hf) do
    let some name ← binderName? x | return none
    if names.contains name then return none
    names := names.push name
    let fields := [("domain", toJson 0), ("name", toJson name)]
    let kind := if x == m.f then "function" else if x == m.a || x == m.b then "element" else "set"
    let fields := if x == m.f then ("codomain", toJson 1) :: fields else fields
    binders := binders.push (Json.mkObj (("kind", toJson kind) :: fields))
  let pred := if m.restricted then `MonotoneOn else if m.anti then `Antitone else `Monotone
  let env ← getEnv
  let ctx ← getLCtx
  let ty ← inferType m.hf
  let args := ty.getAppArgs
  let suffix := if m.restricted then #[m.f, vars[5]!] else #[m.f]
  unless ty.getAppFn == mkConst pred [u, v] && importedFrom env pred `Mathlib.Order.Monotone.Defs &&
      args.size == 4 + suffix.size && args.extract 0 2 == #[α, β] && args.extract 4 args.size == suffix &&
      Kernel.isDefEqGuarded env ctx args[2]! m.src.preorder &&
      Kernel.isDefEqGuarded env ctx args[3]! m.dst.preorder do return none
  let fields := [("kind", toJson (if m.anti then "antitone" else "monotone")),
    ("fn", toJson 4), ("orders", toJson #[2, 3])]
  if !m.restricted then return some (binders.push (Json.mkObj fields))
  let s := vars[5]!
  let set := mkApp (mkConst `Set [u]) α
  unless !m.anti && (← inferType s) == set && importedFrom env `Set `Mathlib.Data.Set.Defs &&
      importedFrom env `Set.instMembership `Mathlib.Data.Set.Defs do return none
  binders := binders.push (Json.mkObj (("set", toJson 5) :: fields))
  let inst := mkApp (mkConst `Set.instMembership [u]) α
  for x in #[m.a, m.b], h in m.members do
    unless (← inferType h) == mkApp5 (mkConst ``Membership.mem [u, u]) α set inst s x do return none
    binders := binders.push (Json.mkObj [("kind", toJson "member"), ("set", toJson 5),
      ("element", toJson (vars.idxOf x))])
  return some binders

private def leOfPreorder (e : Extremum) (pre : Expr) : Expr :=
  let inst := mkApp2 (mkConst `Preorder.toLE [e.level]) e.carrier pre
  mkApp2 (mkConst ``LE.le [e.level]) e.carrier inst

-- The dual uses hf through a specific transport. Check its entire target telescope,
-- including the order of the membership proofs, not just the name of the cast.
private def MapLaw.mapping? (m : MapLaw) (pred le imageLe : Expr) : MetaM (Option Expr) := do
  if m.src.isMax then return some m.hf
  let cast := if m.restricted then `MonotoneOn._to_dual_cast_4
    else if m.anti then `Antitone._to_dual_cast_2 else `Monotone._to_dual_cast_2
  unless importedFrom (← getEnv) cast `Mathlib.Order.Monotone.Defs do return none
  let witness := mkAppN (mkConst cast [m.src.level, m.dst.level]) pred.getAppArgs
  let xs := if m.restricted then #[m.a, m.members[0]!, m.b, m.members[1]!] else #[m.a, m.b]
  let (p, q) := if m.anti then (m.a, m.b) else (m.b, m.a)
  let result := mkApp2 imageLe (mkApp m.f p) (mkApp m.f q)
  let target ← mkForallFVars xs (← mkArrow (mkApp2 le m.b m.a) result)
  return some (mkApp4 (mkConst ``Eq.mp [.zero]) pred target witness m.hf)

private def reduction (e : Extremum) (restricted right : Bool) : Name × Expr :=
  let law := if restricted then
      if e.isMax then (if right then `max_eq_right else `max_eq_left)
      else (if right then `min_eq_right else `min_eq_left)
    else if e.isMax then (if right then `sup_of_le_right else `sup_of_le_left)
    else (if right then `inf_of_le_right else `inf_of_le_left)
  (law, mkApp2 (mkConst law [e.level]) e.carrier (if restricted then e.order else e.semilattice))

-- Match the whole simplifier path: lift the input reduction through f and Eq,
-- reduce the output to the same image, then close by eq_self.
private def MapLaw.simplification (m : MapLaw) (goal selected input output : Expr) : MetaM Expr := do
  let α := m.src.carrier
  let β := m.dst.carrier
  let u := m.src.level.succ
  let v := m.dst.level.succ
  let lhs := goal.appFn!.appArg!
  let rhs := goal.appArg!
  let image := mkApp m.f selected
  let eq := mkApp (mkConst ``Eq [v]) β
  let prop := mkSort .zero
  let mapped := mkApp6 (mkConst ``congrArg [u, v]) α β lhs.appArg! selected m.f input
  let lifted := mkApp6 (mkConst ``congrArg [v, v]) β (← mkArrow β prop) lhs image eq mapped
  let both := mkApp8 (mkConst ``congr [v, .one]) β prop (mkApp eq lhs) (mkApp eq image)
    rhs image lifted output
  let last := mkApp2 (mkConst ``eq_self [v]) β image
  let trans := mkApp6 (mkConst ``Eq.trans [.one]) prop goal (mkApp2 eq image image)
    (mkConst ``True) both last
  return mkApp2 (mkConst ``of_eq_true) goal trans

private def MapLaw.proof? (m : MapLaw) (vars : Array Expr) (goal value : Expr) : MetaM (Option Json) := do
  let env ← getEnv
  unless fromLinearOrder env `le_total &&
      (m.restricted || importedFrom env `instDistribLatticeOfLinearOrder `Mathlib.Order.Lattice) do
    return none
  let pred ← inferType m.hf
  let le := leOfPreorder m.src pred.getAppArgs[2]!
  let imageLe := leOfPreorder m.dst pred.getAppArgs[3]!
  let some mapping ← m.mapping? pred le imageLe | return none
  let compare := leOfPreorder m.src m.src.preorder
  let (first, second) := if m.src.isMax then (m.a, m.b) else (m.b, m.a)
  let total := mkApp2 (m.src.atOrder `le_total) first second
  let forward := mkApp2 compare first second
  let backward := mkApp2 compare second first
  let motive := mkLambda `h .default (mkApp2 (mkConst ``Or) forward backward) goal
  let mut expected := mkApp4 (mkConst ``Or.casesOn) forward backward motive total
  let mut cases := #[]
  for right in #[true, false] do
    let (input, reduceIn) := reduction m.src m.restricted right
    let (output, reduceOut) := reduction m.dst m.restricted right
    let origin := if m.restricted then `Mathlib.Order.Defs.LinearOrder else `Mathlib.Order.Defs.Lattice
    unless importedFrom env input origin && importedFrom env output origin do return none
    let (x, y) := if right then (m.a, m.b) else (m.b, m.a)
    let (lo, hi) := if m.src.isMax then (x, y) else (y, x)
    let (p, q) := if m.anti then (hi, lo) else (lo, hi)
    let ids := fun a b => toJson #[vars.idxOf a, vars.idxOf b]
    let mut fields := [("le", ids lo hi), ("imageLe", ids p q), ("select", toJson (vars.idxOf y)),
      ("input", toJson input.toString), ("output", toJson output.toString)]
    let h := mkBVar 0
    let mut mapped := mkApp3 mapping x y h
    if m.restricted then
      let members := if right then m.members else m.members.reverse
      fields := ("members", toJson (members.map (vars.idxOf ·))) :: fields
      -- Inside the lambda #0 is its own premise k; outside it #0 is this branch's h.
      let app := mkApp5 mapping x members[0]! y members[1]! (mkBVar 0)
      let result := mkApp2 imageLe (mkApp m.f p) (mkApp m.f q)
      let wrap := mkLambda `k .default (mkApp2 le lo hi) (mkApp2 (mkConst ``eq_true) result app)
      mapped := mkApp2 (mkConst ``of_eq_true) result (mkApp wrap h)
    let src := mkApp3 reduceIn m.a m.b h
    let dst := mkApp3 reduceOut (mkApp m.f m.a) (mkApp m.f m.b) mapped
    let body ← m.simplification goal y src dst
    expected := mkApp expected (mkLambda `h .default (mkApp2 compare lo hi) body)
    cases := cases.push (Json.mkObj fields)
  -- Structural equality here is intentional: proof irrelevance would accept unrelated evidence.
  unless value == (← mkLambdaFVars vars expected) do return none
  let .ok ty := Kernel.check env (← getLCtx) expected | return none
  unless Kernel.isDefEqGuarded env (← getLCtx) ty goal do return none
  return some (Json.mkObj [("rule", toJson "mapCases"), ("theorem", toJson "le_total"),
    ("hypothesis", toJson (vars.idxOf m.hf)), ("cases", Json.arr cases)])

def extremumMap? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  let arity := thm.type.getForallArity
  unless (arity == 8 || arity == 11) && thm.type.getForallBody.consumeMData.isAppOfArity ``Eq 3 do
    return none
  forallTelescope thm.type fun vars goal => do
    let goal := goal.consumeMData
    let_expr Eq β lhs rhs := goal | return none
    let .app f (.app (.app op a) b) := lhs | return none
    let .app (.app op' fa) fb := rhs | return none
    let i := if arity == 8 then 5 else 6
    unless vars.size == arity && β == vars[1]! && f == vars[4]! && a == vars[i]! &&
        b == vars[i + 1]! && fa == mkApp f a && fb == mkApp f b do return none
    let some src ← extremum? vars[0]! vars[2]! op | return none
    let some dst ← extremum? β vars[3]! op' | return none
    unless goal.getAppFn == mkConst ``Eq [dst.level.succ] &&
        op.getAppFn.constLevels! == [src.level] && op'.getAppFn.constLevels! == [dst.level] do
      return none
    let m : MapLaw := ⟨src, dst, f, a, b, vars[i + 2]!, vars.extract (i + 3) arity⟩
    let some binders ← m.binders? vars | return none
    let applyF := fun arg => Json.mkObj [("fn", toJson 4), ("arg", arg)]
    let term := fun (e : Extremum) (order : Nat) x y => Json.mkObj [("op", toJson e.symbol),
      ("order", toJson order), ("operands", Json.arr #[x, y])]
    let x := toJson i
    let y := toJson (i + 1)
    let args := Json.arr #[applyF (term src 2 x y), term dst 3 (applyF x) (applyF y)]
    let row := [("name", toJson thm.name.toString), ("kind", toJson "extremumMap"),
      ("binders", Json.arr binders), ("args", args)]
    if incomplete then return some (Json.mkObj row)
    let proof? ← m.proof? vars goal thm.value
    return some (Json.mkObj (match proof? with | some p => ("proof", p) :: row | none => row))

end AsMath
