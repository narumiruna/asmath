import AsMath.Operand

open Lean Meta
namespace AsMath

structure Extremum where
  carrier : Expr
  order : Expr
  level : Level
  isMax : Bool

def Extremum.atOrder (e : Extremum) (n : Name) : Expr :=
  mkApp2 (mkConst n [e.level]) e.carrier e.order

def Extremum.symbol (e : Extremum) : String :=
  if e.isMax then "max" else "min"

def orderBinders : Array Json :=
  #[Json.mkObj [("kind", toJson "type")],
    Json.mkObj [("kind", toJson "linearOrder"), ("domain", toJson 0)]]

def Extremum.semilattice (e : Extremum) : Expr :=
  let lattice := mkApp2 (mkConst `DistribLattice.toLattice [e.level]) e.carrier
    (e.atOrder `instDistribLatticeOfLinearOrder)
  let proj := if e.isMax then `Lattice.toSemilatticeSup else `Lattice.toSemilatticeInf
  mkApp2 (mkConst proj [e.level]) e.carrier lattice

def Extremum.monotoneLaw (e : Extremum) (fixedLeft : Bool) : Name :=
  if e.isMax then (if fixedLeft then `sup_le_sup_left else `sup_le_sup_right)
  else (if fixedLeft then `inf_le_inf_left else `inf_le_inf_right)

def Extremum.preorder (e : Extremum) : Expr :=
  mkApp2 (mkConst `PartialOrder.toPreorder [e.level]) e.carrier (e.atOrder `LinearOrder.toPartialOrder)

def Extremum.relation (e : Extremum) (strict : Bool) : Expr :=
  let projection := if strict then `Preorder.toLT else `Preorder.toLE
  mkApp2 (mkConst projection [e.level]) e.carrier e.preorder

def Extremum.elementBinders? (e : Extremum) (elements : Array Expr) : MetaM (Option (Array Json)) := do
  let mut binders := orderBinders
  let mut names := #["max", "min"]
  for v in elements do
    unless (← inferType v) == e.carrier do return none
    let some name ← binderName? v | return none
    if names.contains name then return none
    names := names.push name
    binders := binders.push (Json.mkObj [("kind", toJson "element"), ("domain", toJson 0),
      ("name", toJson name)])
  return some binders

def fromLinearOrder (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i =>
    env.allImportedModuleNames[i.toNat]! == `Mathlib.Order.Defs.LinearOrder

-- The instance may come through the lattice hierarchy. Compare it with the
-- projection of this binder, not with the result of a new instance search.
def extremum? (α ord op : Expr) : MetaM (Option Extremum) := do
  let #[domain, inst] := op.getAppArgs | return none
  let .sort (.succ u) ← inferType α | return none
  unless domain == α && (← inferType ord) == mkApp (mkConst `LinearOrder [u]) α do return none
  let some (isMax, projection) := (match op.getAppFn.constName? with
    | some ``Max.max => some (true, `LinearOrder.toMax)
    | some ``Min.min => some (false, `LinearOrder.toMin)
    | _ => none) | return none
  let env ← getEnv
  unless fromLinearOrder env `LinearOrder && fromLinearOrder env projection do return none
  let e : Extremum := ⟨α, ord, u, isMax⟩
  unless ← isDefEq inst (e.atOrder projection) do return none
  return some e

end AsMath
