import AsMath.Operand

open Lean Meta
namespace AsMath
namespace ErrorBound

private def real := mkConst `Real
private def atReal (n : Name) := mkApp (mkConst n [.zero]) real
private def le := mkApp (atReal ``LE.le) (mkConst `Real.instLE)
private def lt := mkApp (atReal ``LT.lt) (mkConst `Real.instLT)
private def zero := mkApp2 (atReal ``OfNat.ofNat) (mkRawNatLit 0)
  (mkApp (atReal ``Zero.toOfNat0) (mkConst `Real.instZero))
private def one := mkApp2 (atReal ``OfNat.ofNat) (mkRawNatLit 1)
  (mkApp (atReal ``One.toOfNat1) (mkConst `Real.instOne))
private def cast (k : Expr) := mkApp2 (atReal ``Nat.cast) (mkConst `Real.instNatCast) k
private def log := mkConst `Real.log

private def div (a b : Expr) (inst := mkConst `Real.instDivInvMonoid) :=
  let d := mkApp (atReal `DivInvMonoid.toDiv) inst
  mkApp6 (mkConst ``HDiv.hDiv [0, 0, 0]) real real real (mkApp (atReal ``instHDiv) d) a b

private def pow (q k : Expr) :=
  let p := mkApp (atReal `NPow.toPow) (mkApp (atReal `Monoid.toNPow) (mkConst `Real.instMonoid))
  let inst := mkApp3 (mkConst ``instHPow [0, 0]) real (mkConst ``Nat) p
  mkApp6 (mkConst ``HPow.hPow [0, 0, 0]) real (mkConst ``Nat) real inst q k

private def numericBinders? (xs : Array Expr) : MetaM (Option (Array Json)) := do
  let mut names := #["log", "ln"]
  let mut binders := #[]
  for x in xs, i in [:xs.size] do
    unless (← inferType x) == (if i == 0 then mkConst ``Nat else real) do return none
    let name? ← if (← getLCtx).getRoundtrippingUserName? x.fvarId! == some `ε then
        pure (some "ε")
      else binderName? x
    let some name := name? | return none
    if names.contains name then return none
    names := names.push name
    binders := binders.push (json% {kind: $(if i == 0 then "nat" else "real"), name: $name})
  return some binders

-- Use the projections of the imported real structures, not instance search in the source file.
private def order := mkConst `Real.partialOrder
private def strictRing := mkConst `Real.instIsStrictOrderedRing
private def semifield := mkApp (atReal `Field.toSemifield) (mkConst `Real.instField)
private def group := mkApp (atReal `DivisionSemiring.toGroupWithZero)
  (mkApp (atReal `Semifield.toDivisionSemiring) semifield)

private def reflect (left : Bool) : Expr :=
  let (strict, weak, refl) := if left then
      (`IsStrictOrderedRing.toPosMulStrictMono, `PosMulStrictMono.toPosMulReflectLE,
        `PosMulReflectLE.toPosMulReflectLT)
    else (`IsStrictOrderedRing.toMulPosStrictMono, `MulPosStrictMono.toMulPosReflectLE,
        `MulPosReflectLE.toMulPosReflectLT)
  let ring := mkConst `Real.semiring
  let mz := mkApp (atReal `instMulZeroClassOfSemiring) ring
  let mono := mkApp3 (atReal strict) ring order strictRing
  let reflected := mkApp4 (atReal weak) (mkApp (atReal `MulZeroClass.toMul) mz)
    (mkApp (atReal `MulZeroClass.toZero) mz) (mkConst `Real.linearOrder) mono
  mkApp3 (atReal refl) mz order reflected

private def proof? (xs : Array Expr) (middle : Expr) : MetaM (Option (Expr × Json)) := do
  let fromModule := importedFrom (← getEnv)
  let groupLaw := fun n => fromModule n `Mathlib.Algebra.Order.GroupWithZero.Basic
  unless fromModule `LE.le.trans `Mathlib.Order.Basic do return none
  let trans := mkApp (atReal `LE.le.trans) (mkConst `Real.instPreorder)
  match xs with
  | #[k, c, ε, r, hk, hε, h, count] =>
    unless groupLaw `div_le_iff₀ && groupLaw `div_le_iff₀' &&
        fromModule `Nat.cast_pos `Mathlib.Data.Nat.Cast.Order.Ring do return none
    let comm := mkApp (atReal `Semifield.toCommGroupWithZero) semifield
    let first := mkApp7 (atReal `div_le_iff₀') comm order (reflect true) (cast k) c ε hε
    let product ← mkAppM ``Iff.mp #[first, count]
    let pos := mkApp5 (atReal `Nat.cast_pos) (mkConst `Real.semiring) order
      (mkConst `Real.instIsOrderedRing) (mkConst `Real.instNontrivial) k
    let hk' ← mkAppM ``Iff.mpr #[pos, hk]
    let last := mkApp7 (atReal `div_le_iff₀) group order (reflect false) ε c (cast k) hk'
    let bound ← mkAppM ``Iff.mpr #[last, product]
    return some (mkApp5 trans r middle ε h bound, json% {
      rule: "transitivity", "theorem": "LE.le.trans", first: 6, steps: [
        {lemma: "div_le_iff₀'", direction: "mp", positive: 5, source: 7},
        {lemma: "div_le_iff₀", direction: "mpr", positive: {lemma: "Nat.cast_pos", source: 4}}]})
  | #[k, c, q, ε, r, hq, hq', hc, hε, h, count] =>
    unless groupLaw `le_div_iff₀ && groupLaw `div_pos &&
        fromModule `div_le_iff_of_neg `Mathlib.Algebra.Order.Field.Basic &&
        fromModule `Real.log_neg `Mathlib.Analysis.SpecialFunctions.Log.Basic &&
        fromModule `Real.pow_le_iff_le_log `Mathlib.Analysis.SpecialFunctions.Pow.Real do return none
    -- The ratio in the proof uses division projected from the field via GroupWithZero.
    let ratio := div ε c (mkApp (atReal `GroupWithZero.toDivInvMonoid) group)
    let neg := mkApp3 (mkConst `Real.log_neg) q hq hq'
    let first := mkApp8 (atReal `div_le_iff_of_neg) (mkConst `Real.instField) order (reflect true)
      strictRing (cast k) (mkApp log ratio) (mkApp log q) neg
    let product ← mkAppM ``Iff.mp #[first, count]
    let pos := mkApp7 (atReal `div_pos) group order (reflect true) ε c hε hc
    let equiv := mkApp5 (mkConst `Real.pow_le_iff_le_log) q ratio k hq pos
    let power ← mkAppM ``Iff.mpr #[equiv, product]
    let last := mkApp7 (atReal `le_div_iff₀) group order (reflect false) (pow q k) ε c hc
    let bound ← mkAppM ``Iff.mp #[last, power]
    return some (mkApp5 trans r middle ε h bound, json% {
      rule: "transitivity", "theorem": "LE.le.trans", first: 9, steps: [
        {lemma: "div_le_iff_of_neg", direction: "mp", negative: {lemma: "Real.log_neg", sources: [5, 6]}, source: 10},
        {lemma: "Real.pow_le_iff_le_log", direction: "mpr", base: 5, positive: {lemma: "div_pos", sources: [8, 7]}},
        {lemma: "le_div_iff₀", direction: "mp", positive: 7}]})
  | _ => return none

end ErrorBound
open ErrorBound

def errorBound? (thm : TheoremVal) (incomplete : Bool) : MetaM (Option Json) := do
  let n := thm.type.getForallArity
  let env ← getEnv
  unless (n == 8 || n == 11) && thm.type.getForallBody.consumeMData.isAppOfArity ``LE.le 4 &&
      importedFrom env `Real `Mathlib.Basic.Real.Basic do return none
  forallTelescope thm.type fun xs goal => do
    let i := if n == 8 then 4 else 5
    unless xs.size == n do return none
    let some numbers ← numericBinders? (xs.extract 0 i) | return none
    let k := xs[0]!
    let c := xs[1]!
    let ε := xs[i - 2]!
    let r := xs[i - 1]!
    unless goal.consumeMData == mkApp2 le r ε do return none
    let pos := mkApp lt zero
    let (middle, types, hypotheses) ← if n == 8 then do
        let z := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit 0)
          (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 0))
        let hk := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) z k
        let mid := div c (cast k)
        pure (mid, #[hk, mkApp pos ε, mkApp2 le r mid, mkApp2 le (div c ε) (cast k)], json% [
          {kind: "positive", arg: 0}, {kind: "positive", arg: 2},
          {kind: "le", args: [3, {div: [1, {cast: 0}]}]}, {kind: "le", args: [{div: [1, 2]}, {cast: 0}]}])
      else do
        unless importedFrom env `Real.log `Mathlib.Analysis.SpecialFunctions.Log.Basic do return none
        let q := xs[2]!
        let mid := mkApp6 (mkConst ``HMul.hMul [0, 0, 0]) real real real
          (mkApp (atReal ``instHMul) (mkConst `Real.instMul)) (pow q k) c
        let threshold := div (mkApp log (div ε c)) (mkApp log q)
        pure (mid, #[mkApp pos q, mkApp2 lt q one, mkApp pos c, mkApp pos ε, mkApp2 le r mid,
          mkApp2 le threshold (cast k)], json% [
          {kind: "positive", arg: 2}, {kind: "belowOne", arg: 2},
          {kind: "positive", arg: 1}, {kind: "positive", arg: 3},
          {kind: "le", args: [4, {mul: [{pow: [2, 0]}, 1]}]},
          {kind: "le", args: [{div: [{log: {div: [3, 1]}}, {log: 2}]}, {cast: 0}]}])
    unless (← (xs.extract i n).mapM inferType) == types do return none
    let .arr hypotheses := hypotheses | return none
    let row := json% {name: $(thm.name.toString), kind: "errorBound",
      binders: $(numbers ++ hypotheses), args: [$(i - 1), $(i - 2)]}
    if incomplete then return some row
    let some (expected, evidence) ← proof? xs middle | return some row
    -- Compare the complete proof structurally. Definitional equality would erase proof identity.
    unless thm.value == (← mkLambdaFVars xs expected) do return some row
    let .ok ty := Kernel.check env (← getLCtx) thm.value | return some row
    unless Kernel.isDefEqGuarded env (← getLCtx) ty thm.type do return some row
    return some (row.setObjVal! "proof" evidence)

end AsMath
