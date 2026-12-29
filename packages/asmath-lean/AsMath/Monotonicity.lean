import AsMath.Extremum

open Lean Meta
namespace AsMath

-- Compare the arguments of the expression being bounded with those of its
-- upper (max) or lower (min) bound. A fixed argument needs no hypothesis.
private structure Slot where
  item : Expr
  boundArg : Expr
  hyp? : Option Expr

private def slot? (e : Extremum) (item boundArg : Expr) (hyps : Array Expr) :
    MetaM (Option Slot) := do
  if item == boundArg then return some ⟨item, boundArg, none⟩
  let (lo, hi) := if e.isMax then (item, boundArg) else (boundArg, item)
  for h in hyps do
    let_expr LE.le α cmp x y := (← inferType h).consumeMData | continue
    if α == e.carrier && x == lo && y == hi && (← isDefEq cmp (e.relation false)) then
      return some ⟨item, boundArg, some h⟩
  return none

private def citation? (max : Bool) (l r : Slot) : Option (Name × Array Expr) := do
  match l.hyp?, r.hyp? with
  | some p, some q =>
    return (if max then `sup_le_sup else `inf_le_inf, #[l.item, l.boundArg, r.item, r.boundArg, p, q])
  | none, some h =>
    return if max then (`sup_le_sup_left, #[r.item, r.boundArg, h, l.item])
      else (`inf_le_inf_left, #[r.item, r.boundArg, l.item, h])
  | some h, none =>
    return if max then (`sup_le_sup_right, #[l.item, l.boundArg, h, r.item])
      else (`inf_le_inf_right, #[l.item, l.boundArg, r.item, h])
  | none, none => none

-- The imported citation can be opaque. Independently check the two chains
-- and the upper/lower bound argument used to explain it to the reader.
private def checkBounds (e : Extremum) (l r : Slot) (bound goal : Expr) : MetaM Bool := do
  let (first, second, combine) := if e.isMax then (`le_max_left, `le_max_right, `max_le)
    else (`min_le_left, `min_le_right, `le_min)
  let env ← getEnv
  unless #[first, second, combine].all (fromLinearOrder env) do return false
  let trans := mkApp2 (mkConst `le_trans [e.level]) e.carrier e.preorder
  let chain := fun (s : Slot) (law : Name) =>
    let fact := mkApp2 (e.atOrder law) l.boundArg r.boundArg
    match s.hyp? with
    | none => fact
    | some h =>
      if e.isMax then mkApp5 trans s.item s.boundArg bound h fact
      else mkApp5 trans bound s.boundArg s.item fact h
  let proof := mkApp5 (e.atOrder combine) l.item r.item bound (chain l first) (chain r second)
  let ctx ← getLCtx
  let .ok type := Kernel.check env ctx proof | return false
  return Kernel.isDefEqGuarded env ctx type goal

private def monotonicityProof? (e : Extremum) (l r : Slot) (vars : Array Expr)
    (body bound goal : Expr) : MetaM (Option Json) := do
  let some (law, expected) := citation? e.isMax l r | return none
  unless body.isAppOfArity law (expected.size + 2) &&
      (← findModuleOf? law) == some `Mathlib.Order.Defs.Lattice do return none
  let args := body.getAppArgs
  -- Compare proof arguments by identity, not by proof irrelevance.
  unless args[0]! == e.carrier && (args.extract 2 args.size).map Expr.consumeMData == expected do
    return none
  let lattice := mkApp2 (mkConst `DistribLattice.toLattice [e.level]) e.carrier
    (e.atOrder `instDistribLatticeOfLinearOrder)
  let proj := if e.isMax then `Lattice.toSemilatticeSup else `Lattice.toSemilatticeInf
  let env ← getEnv
  let ctx ← getLCtx
  unless Kernel.isDefEqGuarded env ctx args[1]! (mkApp2 (mkConst proj [e.level]) e.carrier lattice) do
    return none
  let .ok type := Kernel.check env ctx body | return none
  unless Kernel.isDefEqGuarded env ctx type goal && (← checkBounds e l r bound goal) do return none
  return some (Json.mkObj [("rule", toJson "latticeMonotonicity"), ("lemma", toJson law.toString),
    ("arguments", toJson (expected.map (vars.idxOf ·)))])

def extremumMonotonicity? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  let arity := thm.type.getForallArity
  unless (arity == 6 || arity == 8) && thm.type.getForallBody.consumeMData.isAppOfArity ``LE.le 4 do
    return none
  forallTelescope thm.type fun vars goal => do
    let_expr LE.le α cmp lhs rhs := goal.consumeMData | return none
    unless vars.size == arity && α == vars[0]! do return none
    let .app (.app op a) b := lhs | return none
    let .app (.app op' c) d := rhs | return none
    let some e ← extremum? α vars[1]! op | return none
    let some other ← extremum? α vars[1]! op' | return none
    unless e.isMax == other.isMax && (← isDefEq cmp (e.relation false)) do return none
    let start := if arity == 8 then 6 else 5
    let elements := vars.extract 2 start
    let hyps := vars.extract start arity
    let operands := #[a, b, c, d]
    unless elements.all (operands.contains ·) && operands.all (elements.contains ·) &&
        (a != c).toNat + (b != d).toNat == hyps.size do return none
    let some initial ← e.elementBinders? elements | return none
    let (x, y, u, v, bound) := if e.isMax then (a, b, c, d, rhs) else (c, d, a, b, lhs)
    let some l ← slot? e x u hyps | return none
    let some r ← slot? e y v hyps | return none
    let ids := fun p q => toJson #[vars.idxOf p, vars.idxOf q]
    let mut binders := initial
    for h in hyps do
      let_expr LE.le _ _ lo hi := (← inferType h).consumeMData | return none
      binders := binders.push (Json.mkObj [("kind", toJson "comparison"), ("order", toJson 1),
        ("relation", toJson "le"), ("args", ids lo hi)])
    let term := fun p q => Json.mkObj [("op", toJson e.symbol), ("order", toJson 1),
      ("operands", ids p q)]
    let row := [("name", toJson thm.name.toString), ("kind", toJson "extremumMonotonicity"),
      ("binders", Json.arr binders), ("args", Json.arr #[term a b, term c d])]
    if incomplete then return some (Json.mkObj row)
    -- Applying all binders also supplies the arguments of a partial reference.
    let body := (thm.value.beta vars).consumeMData
    let proof? ← monotonicityProof? e l r vars body bound goal
    return some (Json.mkObj (match proof? with | some p => ("proof", p) :: row | none => row))

end AsMath
