import AsMath.Operand

open Lean Meta
namespace AsMath

-- The form represents (sum of coefficients times variables) ≤ bound.
private structure Linear where
  coeffs : Std.HashMap String Int := {}
  bound : Int := 0

private def Linear.inc (s : Linear) (x : String) (n : Int) : Linear :=
  { s with coeffs := s.coeffs.insert x (s.coeffs.getD x 0 + n) }

private def Linear.collect (s : Linear) (m : Int) : Operand → Linear
  | .var x => s.inc x m
  | .nat n => { s with bound := s.bound - m * n }
  | .add a b => (s.collect m a).collect m b

private def Linear.ofPair (p : Inequality) : Linear :=
  (({} : Linear).collect 1 p.1).collect (-1) p.2

private def Linear.add (s : Linear) (m : Nat) (t : Linear) : Linear :=
  t.coeffs.fold (fun acc x n => acc.inc x (m * n))
    { s with bound := s.bound + m * t.bound }

private structure Evidence where
  tree : Certificate
  form : Linear
  negations : Nat := 0
  hypotheses : Nat := 0

private def Evidence.tidy (p : Evidence) : Evidence := Id.run do
  let g := p.form.coeffs.fold (fun g _ n => g.gcd n.natAbs) 0
  if g ≤ 1 then return p
  -- Integer division by a positive gcd rounds a possibly negative upper bound down.
  let form := { bound := p.form.bound / g, coeffs := p.form.coeffs.map (fun _ c => c / g) : Linear }
  return { p with form, tree := .divide p.tree }

abbrev Derive := Inequality → Expr → StateT Nat MetaM (Option Proof)

private def input? (derive : Derive) (goal : Inequality) (neg p : Expr) :
    StateT Nat MetaM (Option Evidence) := do
  if p.isAppOf ``Lean.Omega.Int.ofNat_le_of_le then
    let #[x, y, h] := p.getAppArgs | return none
    if h.containsFVar neg.fvarId! then return none
    let some a ← operand? x | return none
    let some b ← operand? y | return none
    let some source ← derive (a, b) h | return none
    return some { tree := .given source, form := .ofPair (a, b), hypotheses := 1 }
  let_expr Int.add_one_le_of_lt _ _ h := p | return none
  let_expr Lean.Omega.Int.ofNat_lt_of_lt _ _ lt := h | return none
  let_expr Nat.lt_of_not_le _ _ n := lt | return none
  if n != neg then return none
  return some { tree := .negated, form := .ofPair (.add goal.2 (.nat 1), goal.1), negations := 1 }

-- Only traverse constraint evidence. Other arguments can mention unused variables.
private def evidence? (derive : Derive) (goal : Inequality) (neg e : Expr) :
    StateT Nat MetaM (Option Evidence) := do
  let remaining ← get
  if remaining == 0 then return none
  set (remaining - 1)
  match e with
  | .app (.app f x) y =>
    let some name := f.getAppFn.constName? | return none
    if name == ``Lean.Omega.tidy_sat then return (← evidence? derive goal neg y).map Evidence.tidy
    if name == ``Lean.Omega.Constraint.addInequality_sat then
      let_expr le_of_le_of_eq _ _ _ _ _ h _ := y | return none
      let_expr Int.sub_nonneg_of_le _ _ p := h | return none
      return ← input? derive goal neg p
    let (m, n) ←
      if name == ``Lean.Omega.combo_sat' then do
        let #[_, _, a, _, b, _, _] := f.getAppArgs | return none
        let some ca ← getIntValue? a | return none
        let some cb ← getIntValue? b | return none
        -- Orient all inputs as upper bounds; the solver also uses lower bounds.
        pure (ca.natAbs, cb.natAbs)
      else if name == ``Lean.Omega.Constraint.combine_sat' then pure (1, 1)
      else return none
    if m == 0 || n == 0 then return none
    let some left ← evidence? derive goal neg x | return none
    let some right ← evidence? derive goal neg y | return none
    return some {
      tree := .combine m n left.tree right.tree
      form := (({} : Linear).add m left.form).add n right.form
      negations := left.negations + right.negations
      hypotheses := left.hypotheses + right.hypotheses
    }
  | _ => return none

-- A module may expose only a theorem's type. Do not guess a missing proof body.
def theoremBody? (application : Expr) : MetaM (Option Expr) := do
  let .const head levels := application.getAppFn | return none
  let .thmInfo thm ← getConstInfo head | return none
  if thm.type.hasSorry || thm.value.hasSorry then return none
  let body := thm.value.instantiateLevelParams thm.levelParams levels
  return some (body.beta application.getAppArgs).consumeMData

def explainArithmetic? (derive : Derive) (goal : Inequality) (value : Expr) :
    StateT Nat MetaM (Option Proof) := do
  let_expr Decidable.byContradiction _ _ h := value | return none
  lambdaTelescope h fun vars body => do
    let #[neg] := vars | return none
    let some certificate ← theoremBody? body | return none
    let_expr Lean.Omega.Constraint.not_sat'_of_isImpossible _ _ _ _ tree := certificate
      | return none
    let some p ← evidence? derive goal neg tree | return none
    unless p.negations == 1 && p.hypotheses > 0 && p.form.bound < 0 &&
        p.form.coeffs.all (fun _ c => c == 0) do return none
    return some (.contradiction goal p.tree)

end AsMath
