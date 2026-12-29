import AsMath.Extremum

open Lean Meta
namespace AsMath

-- F(t) fixes one slot of the outer operation. The claim is
-- F(g(x, y)) = g(F(x), F(y)), where g is the other extremum.
private structure Distribution where
  outer : Extremum
  inner : Extremum
  f : Expr
  g : Expr
  fixedLeft : Bool
  fixed : Expr
  x : Expr
  y : Expr

private def Distribution.applyAt (d : Distribution) (t : Expr) : Expr :=
  if d.fixedLeft then mkApp2 d.f d.fixed t else mkApp2 d.f t d.fixed

private def Distribution.law (d : Distribution) : Name :=
  if d.outer.isMax then (if d.fixedLeft then `sup_inf_left else `sup_inf_right)
  else (if d.fixedLeft then `inf_sup_left else `inf_sup_right)

-- Verify an alternative derivation, not the hidden body of the cited theorem.
-- In each case the two sides reduce to the same F(t) by monotonicity.
private def Distribution.checkCases (d : Distribution) (goal : Expr) (vars : Array Expr) :
    MetaM (Option Json) := do
  let e := d.outer
  let α := e.carrier
  let env ← getEnv
  let mono := e.monotoneLaw d.fixedLeft
  let (pickLeft, pickRight) :=
    if e.isMax then (`min_eq_left, `min_eq_right) else (`max_eq_left, `max_eq_right)
  unless #[`le_total, pickLeft, pickRight].all (fromLinearOrder env) &&
      (← findModuleOf? mono) == some `Mathlib.Order.Defs.Lattice do return none
  let le := mkApp2 (mkConst ``LE.le [e.level]) α (e.relation false)
  let u := e.level.succ
  let F := mkLambda `t .default α (d.applyAt (mkBVar 0))
  let branch := fun (lo hi : Expr) => withLocalDeclD `h (mkApp2 le lo hi) fun h => do
    let selected := if e.isMax then lo else hi
    let choose := e.atOrder (if selected == d.x then pickLeft else pickRight)
    let preserve := mkApp2 (mkConst mono [e.level]) α e.semilattice
    let mapped := if e.isMax then mkApp4 preserve lo hi h d.fixed
      else mkApp4 preserve hi lo d.fixed h
    let first := mkApp3 choose d.x d.y h
    let second := mkApp3 choose (d.applyAt d.x) (d.applyAt d.y) mapped
    let inner := mkApp2 d.g d.x d.y
    let outer := mkApp2 d.g (d.applyAt d.x) (d.applyAt d.y)
    let lhs := mkApp6 (mkConst ``congrArg [u, u]) α α inner selected F first
    let rhs := mkApp4 (mkConst ``Eq.symm [u]) α outer (d.applyAt selected) second
    let proof := mkApp6 (mkConst ``Eq.trans [u]) α (d.applyAt inner) (d.applyAt selected) outer lhs rhs
    let evidence := Json.mkObj [("le", toJson #[vars.idxOf lo, vars.idxOf hi]),
      ("select", toJson (vars.idxOf selected))]
    return (← mkLambdaFVars #[h] proof, evidence)
  let (forward, first) ← branch d.x d.y
  let (backward, second) ← branch d.y d.x
  let total := mkApp2 (e.atOrder `le_total) d.x d.y
  let proof := mkApp6 (mkConst ``Or.elim) (mkApp2 le d.x d.y) (mkApp2 le d.y d.x) goal
    total forward backward
  let .ok ty := Kernel.check env (← getLCtx) proof | return none
  unless Kernel.isDefEqGuarded env (← getLCtx) ty goal do return none
  return some (Json.arr #[first, second])

private def Distribution.proof? (d : Distribution) (body goal : Expr) (vars : Array Expr) :
    MetaM (Option Json) := do
  let e := d.outer
  let expected := if d.fixedLeft then #[d.fixed, d.x, d.y] else #[d.x, d.y, d.fixed]
  unless body.isAppOfArity d.law 5 &&
      (← findModuleOf? d.law) == some `Mathlib.Order.Defs.Lattice do return none
  let #[α, inst, a, b, c] := body.getAppArgs | return none
  let env ← getEnv
  let ctx ← getLCtx
  unless α == e.carrier && #[a, b, c] == expected &&
      Kernel.isDefEqGuarded env ctx inst (e.atOrder `instDistribLatticeOfLinearOrder) do return none
  let .ok ty := Kernel.check env ctx body | return none
  unless Kernel.isDefEqGuarded env ctx ty goal do return none
  let some cases ← d.checkCases goal vars | return none
  return some (Json.mkObj [("rule", toJson "latticeDistribution"), ("lemma", toJson d.law.toString),
    ("arguments", toJson (expected.map (vars.idxOf ·))), ("cases", cases)])

private def distribution? (α ord lhs rhs : Expr) (elements : Array Expr) :
    MetaM (Option Distribution) := do
  let .app (.app f l) r := lhs | return none
  let fixedLeft := elements.contains l
  let (fixed, pair) := if fixedLeft then (l, r) else (r, l)
  let .app (.app g x) y := pair | return none
  unless elements.all (#[fixed, x, y].contains ·) do return none
  let some outer ← extremum? α ord f | return none
  let some inner ← extremum? α ord g | return none
  unless outer.isMax != inner.isMax do return none
  let d : Distribution := ⟨outer, inner, f, g, fixedLeft, fixed, x, y⟩
  let .app (.app g' fx) fy := rhs | return none
  let matchesAt := fun (arg t : Expr) => do
    let .app (.app op a) b := arg | return false
    return (if fixedLeft then a == fixed && b == t else a == t && b == fixed) && (← isDefEq op f)
  unless (← isDefEq g' g) && (← matchesAt fx x) && (← matchesAt fy y) do return none
  return some d

def extremumDistribution? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  unless thm.type.getForallArity == 5 && thm.type.getForallBody.consumeMData.isAppOfArity ``Eq 3 do
    return none
  forallTelescope thm.type fun vars goal => do
    let #[α, ord, a, b, c] := vars | return none
    let_expr Eq domain lhs rhs := goal.consumeMData | return none
    unless domain == α do return none
    let some d ← distribution? α ord lhs rhs #[a, b, c] | return none
    let some binders ← d.outer.elementBinders? #[a, b, c] | return none
    let term := fun (e : Extremum) x y => Json.mkObj [("op", toJson e.symbol), ("order", toJson 1),
      ("operands", Json.arr #[x, y])]
    let fixed := toJson (vars.idxOf d.fixed)
    let x := toJson (vars.idxOf d.x)
    let y := toJson (vars.idxOf d.y)
    let applyAt := fun t => if d.fixedLeft then term d.outer fixed t else term d.outer t fixed
    let args := Json.arr #[applyAt (term d.inner x y), term d.inner (applyAt x) (applyAt y)]
    let row := [("name", toJson thm.name.toString), ("kind", toJson "extremumDistribution"),
      ("binders", Json.arr binders), ("args", args)]
    if incomplete then return some (Json.mkObj row)
    let proof? ← d.proof? (thm.value.beta vars).consumeMData goal vars
    return some (Json.mkObj (match proof? with | some p => ("proof", p) :: row | none => row))

end AsMath
