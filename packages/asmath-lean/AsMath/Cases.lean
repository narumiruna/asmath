import AsMath.Arithmetic
import AsMath.Extremum

open Lean Meta
namespace AsMath

-- Each leaf derives a contradiction from the selected value. Only follow the
-- proof arguments on this path: an unused mention of the defining law is not evidence.
private def usesSelection (leaf equation : Expr) (left : Bool) : Bool := Id.run do
  let_expr id _ close := leaf.consumeMData | return false
  let_expr Eq.mp _ _ contradiction _ := close | return false
  let_expr Eq.trans _ _ _ _ success _ := contradiction | return false
  let_expr Eq.symm _ _ _ proof := success | return false
  let_expr eq_true _ equality := proof | return false
  let_expr Eq.trans _ _ _ _ transported reduce := equality | return false
  let_expr Eq.mp _ _ _ law := transported | return false
  let select := if left then `ite_eq_left_of_eq_true else `ite_eq_right_of_eq_false
  return law == equation && reduce.isAppOfArity select 6

private def splitBranches? (term : Expr) : Option (Expr × Expr) := do
  let_expr id _ body := term.consumeMData | none
  let_expr Or.casesOn _ _ _ _ lhs rhs := body | none
  let .lam _ _ yes _ := lhs | none
  let .lam _ _ no _ := rhs | none
  return (yes, no)

-- Only unfold the local proof helper applied to this declaration's own binders.
-- A reference to a different proof of the same disjunction is not this evidence.
private def selectionProof (thm : TheoremVal) (e : Extremum) (a b goal : Expr) (vars : Array Expr) :
    MetaM Bool := do
  let body := (thm.value.beta vars).consumeMData
  let some n := body.getAppFn.constName? | return false
  let env ← getEnv
  let helper := privateToUserName n
  unless helper.isInternal && helper.getPrefix == privateToUserName thm.name &&
      (env.getModuleIdxFor? n).isNone && body.getAppArgs == vars do return false
  let some term ← theoremBody? body | return false
  let_expr Classical.byContradiction prop intro := term | return false
  let_expr Lean.Grind.intro_with_eq _ _ _ _ refute := intro | return false
  let law := if e.isMax then `max_def' else `min_def
  unless fromLinearOrder env law && (← isDefEq prop goal) do return false
  let equation := mkApp2 (e.atOrder law) a b
  let .lam _ _ body _ := refute | return false
  let_expr And.casesOn _ _ _ _ branches := body | return false
  let .lam _ _ (.lam _ _ start _) _ := branches | return false
  let some (notRight, notStrict) := splitBranches? start | return false
  let some (neither, notLe) := splitBranches? notRight | return false
  let some (yes, no) := splitBranches? neither | return false
  return usesSelection yes equation true && usesSelection no equation false &&
    usesSelection notLe equation false && usesSelection notStrict equation true

-- Check a direct alternative to the contradiction proof. The strict case
-- needs both the original strict comparison and its non-strict consequence.
private def checkSplit (e : Extremum) (a b p q goal : Expr) (vars : Array Expr) :
    MetaM (Option Json) := do
  let_expr Or left right := goal | return none
  let_expr And eq₁ le := left | return none
  let_expr And eq₂ lt := right | return none
  let first := if e.isMax then `max_eq_left else `min_eq_left
  let second := if e.isMax then `max_eq_right else `min_eq_right
  let env ← getEnv
  unless #[first, second, `le_or_gt].all (fromLinearOrder env) &&
      importedFrom env `le_of_lt `Mathlib.Order.Defs.PartialOrder do return none
  let forward ← withLocalDeclD `h le fun h => do
    let eq := mkApp3 (e.atOrder first) a b h
    let pair := mkApp4 (mkConst ``And.intro) eq₁ le eq h
    mkLambdaFVars #[h] (mkApp3 (mkConst ``Or.inl) left right pair)
  let backward ← withLocalDeclD `h lt fun h => do
    let weak := mkApp5 (mkConst `le_of_lt [e.level]) e.carrier e.preorder q p h
    let eq := mkApp3 (e.atOrder second) a b weak
    let pair := mkApp4 (mkConst ``And.intro) eq₂ lt eq h
    mkLambdaFVars #[h] (mkApp3 (mkConst ``Or.inr) left right pair)
  let split := mkApp2 (e.atOrder `le_or_gt) p q
  let proof := mkApp6 (mkConst ``Or.elim) le lt goal split forward backward
  let ctx ← getLCtx
  let .ok ty := Kernel.check env ctx proof | return none
  unless Kernel.isDefEqGuarded env ctx ty goal do return none
  let cases := #[Json.mkObj [("lemma", toJson first.toString), ("select", toJson (vars.idxOf a))],
    Json.mkObj [("lemma", toJson second.toString), ("select", toJson (vars.idxOf b)),
      ("weaken", toJson "le_of_lt")]]
  return some (Json.mkObj [("rule", toJson "checkedSplit"), ("theorem", toJson "le_or_gt"),
    ("cases", Json.arr cases)])

def extremumCases? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  unless thm.type.getForallArity == 4 && thm.type.getForallBody.consumeMData.isAppOfArity ``Or 2 do
    return none
  forallTelescope thm.type fun vars goal => do
    let #[α, ord, x, y] := vars | return none
    let goal := goal.consumeMData
    let_expr Or left right := goal | return none
    let_expr And eq₁ le := left | return none
    let_expr And eq₂ lt := right | return none
    let_expr Eq _ lhs a := eq₁ | return none
    let_expr Eq _ rhs b := eq₂ | return none
    let .app (.app op u) v := lhs | return none
    let .app (.app op' u') v' := rhs | return none
    unless u == a && v == b && u' == a && v' == b && #[x, y].all (#[a, b].contains ·) do return none
    let some e ← extremum? α ord op | return none
    let some other ← extremum? α ord op' | return none
    let some binders ← e.elementBinders? #[x, y] | return none
    let (p, q) := if e.isMax then (b, a) else (a, b)
    let_expr LE.le domain cmp l r := le | return none
    let_expr LT.lt domain' strict l' r' := lt | return none
    unless other.isMax == e.isMax && domain == α && domain' == α && l == p && r == q &&
        l' == q && r' == p && (← isDefEq cmp (e.relation false)) &&
        (← isDefEq strict (e.relation true)) do return none
    let ids := fun i j => toJson #[vars.idxOf i, vars.idxOf j]
    let term := Json.mkObj [("op", toJson e.symbol), ("order", toJson 1), ("operands", ids a b)]
    let branch := fun t (rel : String) i j => Json.mkObj [("select", toJson (vars.idxOf t)),
      ("relation", toJson rel), ("args", ids i j)]
    let cases := Json.arr #[branch a "le" p q, branch b "lt" q p]
    let row := [("name", toJson thm.name.toString), ("kind", toJson "extremumCases"),
      ("binders", Json.arr binders), ("args", Json.arr #[term, cases])]
    if incomplete || !(← selectionProof thm e a b goal vars) then
      return some (Json.mkObj row)
    let proof? ← checkSplit e a b p q goal vars
    return some (Json.mkObj (match proof? with | some proof => ("proof", proof) :: row | none => row))

end AsMath
