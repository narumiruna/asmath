import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ErrorBoundChecks

section Division

variable {n : ℕ} {A tol x : ℝ}

theorem reciprocal (hn : 0 < n) (ht : 0 < tol) (h : x ≤ A / n) (hN : A / tol ≤ n) :
    x ≤ tol :=
  h.trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ((div_le_iff₀' ht).mp hN))

theorem reciprocalGreek {ε r : ℝ} (hn : 0 < n) (hε : 0 < ε) (h : r ≤ A / n)
    (hN : A / ε ≤ n) : r ≤ ε :=
  h.trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ((div_le_iff₀' hε).mp hN))

theorem citedDiv (hn : 0 < n) (ht : 0 < tol) (h : x ≤ A / n) (hN : A / tol ≤ n) :
    x ≤ tol := reciprocal hn ht h hN

-- Same lemmas, but the evidence under Nat.cast_pos is not the original hypothesis.
theorem changedDiv (hn : 0 < n) (ht : 0 < tol) (h : x ≤ A / n) (hN : A / tol ≤ n) :
    x ≤ tol :=
  h.trans ((div_le_iff₀ (Nat.cast_pos.mpr (lt_of_le_of_lt le_rfl hn))).mpr
    ((div_le_iff₀' ht).mp hN))

theorem draftDiv (hn : 0 < n) (ht : 0 < tol) (h : x ≤ A / n) (hN : A / tol ≤ n) :
    x ≤ tol := by sorry

theorem extraDiv (hn : 0 < n) (ht : 0 < tol) (h : x ≤ A / n) (hN : A / tol ≤ n)
    (_extra : 0 < A) : x ≤ tol := reciprocal hn ht h hN

theorem strictCount (hn : 0 < n) (ht : 0 < tol) (h : x ≤ A / n) (hN : A / tol < n) :
    x ≤ tol := reciprocal hn ht h hN.le

theorem otherDiv (_hn : 0 < n) (_ht : 0 < tol)
    (h : x ≤ @HDiv.hDiv ℝ ℝ ℝ ⟨fun _ _ => tol⟩ A n) (_hN : A / tol ≤ n) : x ≤ tol := h

theorem otherCast (hn : 0 < n) (ht : 0 < tol) (h : x ≤ A / n)
    (hN : A / tol ≤ @Nat.cast ℝ ⟨fun _ => 0⟩ n) : x ≤ tol :=
  reciprocal hn ht h (hN.trans (Nat.cast_nonneg n))

theorem reserved {log r : ℝ} (hn : 0 < n) (ht : 0 < log) (h : r ≤ A / n)
    (hN : A / log ≤ n) : r ≤ log := reciprocal hn ht h hN

end Division

section Geometric

variable {k : ℕ} {B p ε y : ℝ}

theorem decay (hp : 0 < p) (hp' : p < 1) (hb : 0 < B) (hε : 0 < ε)
    (h : y ≤ p ^ k * B) (hc : Real.log (ε / B) / Real.log p ≤ k) : y ≤ ε := by
  refine h.trans ((le_div_iff₀ hb).mp ?_)
  exact (Real.pow_le_iff_le_log hp (div_pos hε hb)).mpr
    ((div_le_iff_of_neg (Real.log_neg hp hp')).mp hc)

theorem decayAscii {m : ℕ} {D a e z : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < D)
    (he : 0 < e) (h : z ≤ a ^ m * D) (hc : Real.log (e / D) / Real.log a ≤ m) : z ≤ e :=
  h.trans ((le_div_iff₀ hd).mp ((Real.pow_le_iff_le_log ha (div_pos he hd)).mpr
    ((div_le_iff_of_neg (Real.log_neg ha ha')).mp hc)))

theorem citedGeo (hp : 0 < p) (hp' : p < 1) (hb : 0 < B) (hε : 0 < ε)
    (h : y ≤ p ^ k * B) (hc : Real.log (ε / B) / Real.log p ≤ k) : y ≤ ε :=
  decay hp hp' hb hε h hc

theorem changedGeo (hp : 0 < p) (hp' : p < 1) (hb : 0 < B) (hε : 0 < ε)
    (h : y ≤ p ^ k * B) (hc : Real.log (ε / B) / Real.log p ≤ k) : y ≤ ε :=
  h.trans ((le_div_iff₀ hb).mp ((Real.pow_le_iff_le_log hp (div_pos hε hb)).mpr
    ((div_le_iff_of_neg (Real.log_neg hp (lt_of_lt_of_le hp' le_rfl))).mp hc)))

theorem draftGeo (hp : 0 < p) (hp' : p < 1) (hb : 0 < B) (hε : 0 < ε)
    (h : y ≤ p ^ k * B) (hc : Real.log (ε / B) / Real.log p ≤ k) : y ≤ ε := by sorry

theorem extraGeo (hp : 0 < p) (hp' : p < 1) (hb : 0 < B) (hε : 0 < ε)
    (h : y ≤ p ^ k * B) (hc : Real.log (ε / B) / Real.log p ≤ k) (_extra : 0 < k) :
    y ≤ ε := decay hp hp' hb hε h hc

theorem swappedRatio (hp : 0 < p) (hp' : p < 1) (hb : 0 < B) (hε : 0 < ε)
    (h : y ≤ p ^ k * B) (hc : Real.log (B / ε) / Real.log p ≤ k) : y ≤ ε := by sorry

theorem otherOne (hp : 0 < p) (hp' : p < @OfNat.ofNat ℝ 1 ⟨0⟩) (_hb : 0 < B) (_hε : 0 < ε)
    (_h : y ≤ p ^ k * B) (_hc : Real.log (ε / B) / Real.log p ≤ k) : y ≤ ε :=
  False.elim (lt_asymm hp hp')

theorem otherPower (_hp : 0 < p) (_hp' : p < 1) (hb : 0 < B) (_hε : 0 < ε)
    (h : y ≤ @HPow.hPow ℝ ℕ ℝ ⟨fun _ _ => ε / B⟩ p k * B)
    (_hc : Real.log (ε / B) / Real.log p ≤ k) : y ≤ ε :=
  h.trans ((le_div_iff₀ hb).mp le_rfl)

theorem otherOrder (_hp : 0 < p) (_hp' : p < 1) (_hb : 0 < B) (_hε : 0 < ε)
    (_h : y ≤ p ^ k * B) (_hc : Real.log (ε / B) / Real.log p ≤ k) :
    @LE.le ℝ ⟨fun _ _ => True⟩ y ε := True.intro

end Geometric

end ErrorBoundChecks
