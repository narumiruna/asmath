import AsMath.IR

open Lean Meta
namespace AsMath

def operand? (e : Expr) : MetaM (Option Operand) := do
  if let some n ← getNatValue? e then
    -- OfNat can be overridden even for Nat.
    unless ← isDefEq e (mkRawNatLit n) do return none
    return some (.nat n)
  match e with
  | .mdata _ body => operand? body
  | .fvar id =>
    let some name := (← getLCtx).getRoundtrippingUserName? id | return none
    return some (.var name.toString)
  | .app (.app op x) y =>
    unless ← isDefEq op (mkConst ``Nat.add) do return none
    let some a ← operand? x | return none
    let some b ← operand? y | return none
    return some (.add a b)
  | _ => return none

end AsMath
