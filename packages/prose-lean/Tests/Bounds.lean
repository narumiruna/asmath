import Mathlib.Order.MinMax

namespace BoundChecks

variable {α : Type*} [LinearOrder α]

theorem upper (z x y : α) (h : max x y ≤ z) : y ≤ z :=
  le_trans (le_max_right ..) h

theorem lower (a b c : α) (h : c ≤ min a b) : c ≤ a :=
  le_trans h (min_le_left ..)

theorem switched (a b c : α) (h : max a b ≤ c) : a ≤ c :=
  ge_trans h (le_max_left ..)

theorem viaIff (a b c : α) (h : max a b ≤ c) : a ≤ c :=
  (max_le_iff.mp h).1

theorem assumed (a b c : α) (_h : max a b ≤ c) (ha : a ≤ c) : a ≤ c :=
  ha

theorem customOp (a b c : α) (h : @Max.max α (Max.mk fun x _ => x) a b ≤ c) : a ≤ c :=
  h

-- Keep the carrier α but reverse both the operation and the relation.
theorem reverseOrder (a b c : α)
    (h : @LE.le α (inferInstance : LE (OrderDual α))
      (@Max.max α (inferInstance : Max (OrderDual α)) a b) c) :
    @LE.le α (inferInstance : LE (OrderDual α)) a c :=
  @le_trans α (inferInstance : Preorder (OrderDual α)) a _ c
    (le_max_left (α := OrderDual α) a b) h

theorem customRelation (a b c : α) (_h : max a b ≤ c) :
    @LE.le α ⟨fun _ _ => True⟩ a c :=
  True.intro

theorem unfinished (a b c : α) (h : max a b ≤ c) : b ≤ c := by
  sorry

end BoundChecks
