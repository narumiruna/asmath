import Mathlib.Order.MinMax

namespace MonotonicityChecks

variable {α : Type*} [LinearOrder α]

theorem reordered (d a c b : α) (hr : b ≤ d) (hl : a ≤ c) : max a b ≤ max c d := by
  exact sup_le_sup hl hr

theorem viaMax (d a c b : α) (hr : b ≤ d) (hl : a ≤ c) : max a b ≤ max c d :=
  max_le_max hl hr

theorem fixedRight (z x y : α) (h : x ≤ y) : min x z ≤ min y z := by
  exact inf_le_inf_right z h

theorem indirect (z x y : α) (h : x ≤ y) : min x z ≤ min y z :=
  inf_le_inf_right z (le_trans h le_rfl)

theorem extra (z x y : α) (h : x ≤ y) (_other : y ≤ z) : min x z ≤ min y z :=
  inf_le_inf_right z h

theorem customOp (z x y : α) (h : x ≤ y) :
    @Max.max α ⟨fun a _ => a⟩ x z ≤ @Max.max α ⟨fun a _ => a⟩ y z := h

theorem otherMax (z x y : α) (h : x ≤ y) :
    max x z ≤ @Max.max α ⟨fun _ _ => max y z⟩ y z := sup_le_sup_right h z

theorem customConclusion (z x y : α) (_h : x ≤ y) :
    @LE.le α ⟨fun _ _ => True⟩ (max x z) (max y z) := True.intro

theorem customPremise (z x y : α) (h : @LE.le α ⟨fun _ _ => False⟩ x y) :
    max x z ≤ max y z := False.elim h

theorem unfinished (z x y : α) (h : x ≤ y) : min x z ≤ min y z := by
  sorry

theorem strict (a b c d : α) (hl : a < c) (hr : b < d) : max a b < max c d :=
  max_lt_max hl hr

end MonotonicityChecks
