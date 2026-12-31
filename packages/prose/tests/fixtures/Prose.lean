set_option doc.verso true

/--
Membership in a closed interval.

Prose: $`x` lies in the closed interval $`[lo, hi]`.
-/
def InRange (lo hi x : Nat) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- Prose: $`k` is a decimal digit. -/
def IsDigit (k : Nat) : Prop :=
  InRange 0 9 k

theorem digit_bound (k : Nat) (h : IsDigit k) : k ≤ 9 :=
  h.2

variable (k : Nat)
#check InRange (x := k + 1) (hi := 9) (lo := 0)
#check InRange 0 9
