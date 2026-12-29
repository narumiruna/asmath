import Mathlib.Order.MinMax

namespace Components

variable {α : Type*} [LinearOrder α]

theorem raised {z x y : α} (h : x ≤ z) : x ≤ max y z :=
  le_sup_of_le_right h

theorem lowered {x y z : α} : z ≤ x → min y z ≤ x :=
  inf_le_of_right_le

theorem strict {x y z : α} (h : z < x) : z < max x y :=
  h.trans_le (le_max_left ..)

theorem other {x y z : α} (h : z < x) : z < max x y :=
  lt_max_of_lt_left h

theorem weakSource {x y z : α} (h : x < y) : x ≤ max y z :=
  le_sup_of_le_left h.le

theorem custom {x y z : α} (h : x ≤ y) :
    x ≤ @max α (Max.mk fun a _ => a) y z :=
  h

theorem trivialLt {x y z : α} (_h : x < y) :
    @LT.lt α (LT.mk fun _ _ => True) x (max y z) :=
  True.intro

theorem unfinished {x y z : α} (h : z < x) : z < max x y := by
  sorry

theorem shadow {x y z : α} (h : z < x) (le_max_left : x ≤ max x y) : z < max x y :=
  h.trans_le le_max_left

end Components
