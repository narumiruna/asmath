import Lean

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
