import Lean

open Lean Meta
namespace AsMath

-- A direct reference, its eta expansion, or the pointwise rewrite under ∀.
-- Comparing proofs by definitional equality would also accept unrelated proofs.
private def usesSelf (field self α op x : Expr) : MetaM Bool := do
  let field := field.consumeMData
  if field == self then return true
  if let .lam _ dom body _ := field then
    return dom == α && (body.instantiate1 x).consumeMData == mkApp self x
  let_expr of_eq_true _ outer := field | return false
  let_expr Eq.trans _ _ _ _ lifted last := outer | return false
  let_expr implies_true _ := last | return false
  let_expr forall_congr _ _ _ point := lifted | return false
  let .lam _ dom body _ := point | return false
  let_expr Eq.trans _ _ _ _ applied refl := body.instantiate1 x | return false
  let_expr eq_self _ arg := refl | return false
  let_expr congrFun' _ _ _ _ rewrite atX := applied | return false
  let_expr congrArg _ _ lhs rhs pred witness := rewrite | return false
  return dom == α && arg == x && atX == x && pred.isAppOfArity ``Eq 1 &&
    (← isDefEq lhs (mkApp2 op x x)) && rhs == x && witness == mkApp self x

-- The referenced lemma can be opaque. Check the separate selection law at (x, x)
-- before explaining the two equal branches, without guessing the lemma's proof.
private def selectsSelf (α op x law : Expr) : MetaM Bool := do
  let .ok type := Kernel.check (← getEnv) (← getLCtx) (mkApp2 law x x) | return false
  let_expr Eq carrier lhs rhs := type | return false
  let_expr ite _ _ _ yes no := rhs | return false
  return carrier == α && (← isDefEq lhs (mkApp2 op x x)) && yes == x && no == x

def orderIdempotence? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  unless thm.type.getForallBody.consumeMData.isAppOfArity ``Std.IdempotentOp 2 do return none
  forallTelescope thm.type fun vars goal => do
    let #[α, ord] := vars | return none
    let .sort (.succ u) ← inferType α | return none
    unless (← inferType ord) == mkApp (mkConst `LinearOrder [u]) α do return none
    let_expr Std.IdempotentOp carrier op := goal.consumeMData | return none
    let #[domain, inst] := op.getAppArgs | return none
    unless carrier == α && domain == α do return none
    let some (symbol, projection, lemmaName, defName) := (match op.getAppFn.constName? with
      | some ``Max.max => some ("max", `LinearOrder.toMax, `max_self, `max_def)
      | some ``Min.min => some ("min", `LinearOrder.toMin, `min_self, `min_def)
      | _ => none) | return none
    let env ← getEnv
    let imported := fun n => (env.getModuleIdxFor? n).any fun i =>
      env.allImportedModuleNames[i.toNat]! == `Mathlib.Order.Defs.LinearOrder
    let atOrder := fun n => mkApp2 (mkConst n [u]) α ord
    unless imported `LinearOrder && imported projection do return none
    unless ← isDefEq inst (atOrder projection) do return none
    let binders := Json.arr #[Json.mkObj [("kind", toJson "type")],
      Json.mkObj [("kind", toJson "linearOrder"), ("domain", toJson 0)]]
    let args := Json.arr #[Json.mkObj [("op", toJson symbol), ("order", toJson 1)]]
    let row := [("name", toJson thm.name.toString), ("kind", toJson "orderIdempotence"),
      ("binders", binders), ("args", args)]
    let statement := some (Json.mkObj row)
    unless !incomplete && imported lemmaName && imported defName do return statement
    let_expr Std.IdempotentOp.mk ty fn field := (thm.value.beta vars).consumeMData
      | return statement
    unless ty == α && fn == op do return statement
    withLocalDeclD `x α fun x => do
      unless ← usesSelf field (atOrder lemmaName) α op x do return statement
      unless ← selectsSelf α op x (atOrder defName) do return statement
      let proof := Json.mkObj [("rule", toJson "self"), ("lemma", toJson lemmaName.toString),
        ("definition", toJson defName.toString)]
      return some (Json.mkObj (("proof", proof) :: row))

end AsMath
