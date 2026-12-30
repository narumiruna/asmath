import Mathlib.Order.MinMax

namespace OrderLawChecks

variable {α : Type*} [LinearOrder α]

theorem spread (z x y : α) : max x (min y z) = min (max x y) (max x z) :=
  sup_inf_left x y z

theorem spreadRight (z x y : α) : max (min x y) z = min (max x z) (max y z) :=
  sup_inf_right x y z

theorem dual (z x y : α) : min x (max y z) = max (min x y) (min x z) :=
  inf_sup_left x y z

theorem dualRight (z x y : α) : min (max x y) z = max (min x z) (min y z) := by
  exact inf_sup_right x y z

theorem throughFirst {y x : α} : min x y ≤ max x y :=
  le_trans (min_le_left x y) (le_max_left x y)

theorem throughSecond {y x : α} : min x y ≤ max x y :=
  le_trans (min_le_right x y) (le_max_right x y)

-- Same propositions, but not the direct applications checked above.
theorem viaMax (z x y : α) : max x (min y z) = min (max x y) (max x z) :=
  max_min_distrib_left x y z

theorem indirect (z x y : α) : max x (min y z) = min (max x y) (max x z) :=
  Eq.trans (sup_inf_left x y z) rfl

theorem reversedChain {y x : α} : min x y ≤ max x y :=
  ge_trans (le_max_left x y) (min_le_left x y)

theorem indirectBound {y x : α} : min x y ≤ max x y :=
  le_trans (le_trans (min_le_left x y) le_rfl) (le_max_left x y)

theorem unfinished (z x y : α) : max x (min y z) = min (max x y) (max x z) := by
  sorry

theorem unfinishedBound {y x : α} : min x y ≤ max x y := by
  sorry

-- True variants outside the two statement shapes.
theorem swapped (z x y : α) : max x (min y z) = min (max x z) (max x y) := by
  rw [min_comm y z, max_min_distrib_left]

theorem repeated (z x _y : α) : max x (min x z) = min (max x x) (max x z) :=
  sup_inf_left x x z

theorem extra (z x y _w : α) : max x (min y z) = min (max x y) (max x z) :=
  sup_inf_left x y z

theorem swappedBound {y x : α} : min x y ≤ max y x :=
  le_trans (min_le_left x y) (le_max_right y x)

theorem repeatedBound {_y x : α} : min x x ≤ max x x :=
  le_trans (min_le_left x x) (le_max_left x x)

theorem extraBound {y x : α} (_h : x ≤ y) : min x y ≤ max x y :=
  le_trans (min_le_left x y) (le_max_left x y)

theorem mixedOrder {y x : α} : min x y ≤ @Max.max α (inferInstance : Max (OrderDual α)) x y :=
  le_rfl

theorem otherRelation {y x : α} : @LE.le α ⟨fun _ _ => True⟩ (min x y) (max x y) :=
  True.intro

-- These applications reduce to the expected values, but the operators are not the order's.
theorem otherMin (z x y : α) :
    max x (@Min.min α ⟨fun _ _ => min y z⟩ y z) = min (max x y) (max x z) :=
  sup_inf_left x y z

theorem otherMax (z x y : α) :
    max x (min y z) = min (max x y) (@Max.max α ⟨fun _ _ => max x z⟩ x z) :=
  sup_inf_left x y z

theorem otherBound {y x : α} : min x y ≤ @Max.max α ⟨fun _ _ => max x y⟩ x y :=
  le_trans (min_le_left x y) (le_max_left x y)

end OrderLawChecks
