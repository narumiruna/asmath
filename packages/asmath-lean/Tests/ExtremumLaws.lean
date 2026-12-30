import Mathlib.Order.MinMax

namespace ExtremumLawChecks

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

-- Change the names and, where supported, the order of the element binders.
@[to_dual splitHigh]
theorem splitLow (y x : α) : min x y = x ∧ x ≤ y ∨ min x y = y ∧ y < x := by
  grind

@[to_dual moveHigh]
theorem moveLow (z x y : α) : min (min x y) z = min (min x z) y := by
  rw [min_assoc, min_comm y, ← min_assoc]

variable {g : α → β} {t : Set α} {x y : α}

@[to_dual localLow]
theorem localHigh (h : MonotoneOn g t) (hx : x ∈ t) (hy : y ∈ t) :
    g (max x y) = max (g x) (g y) := by
  rcases le_total x y with r | r <;>
    simp only [max_eq_right, max_eq_left, h hx hy, h hy hx, r]

@[to_dual preserveLow]
theorem preserveHigh (h : Monotone g) : g (max x y) = max (g x) (g y) := by
  rcases le_total x y with r | r <;> simp [r, h r]

@[to_dual reverseLow]
theorem reverseHigh (h : Antitone g) : g (max x y) = min (g x) (g y) := by
  rcases le_total x y with r | r <;> simp [r, h r]

-- Identical statements without the local proof evidence.
theorem citeSplit (y x : α) : min x y = x ∧ x ≤ y ∨ min x y = y ∧ y < x :=
  min_cases x y

theorem citeSplitHelper (y x : α) : max x y = x ∧ y ≤ x ∨ max x y = y ∧ x < y :=
  splitHigh._proof_1_1 y x

-- The citing theorem's name is a prefix of the actual helper owner's name.
theorem citeNestedSplit.source (y x : α) : min x y = x ∧ x ≤ y ∨ min x y = y ∧ y < x := by
  grind

theorem citeNestedSplit (y x : α) : min x y = x ∧ x ≤ y ∨ min x y = y ∧ y < x :=
  citeNestedSplit.source._proof_1_1 y x

theorem unusedLaw (y x : α) : min x y = x ∧ x ≤ y ∨ min x y = y ∧ y < x := by
  have _unused := min_def x y
  exact min_cases x y

theorem citeMove (z x y : α) : min (min x y) z = min (min x z) y :=
  min_right_comm x y z

-- The same three rewrites, but they act on the opposite side.
theorem backwardsMove (z x y : α) : min (min x y) z = min (min x z) y := by
  symm
  rw [min_assoc, min_comm z, ← min_assoc]

theorem citeLocal (h : MonotoneOn g t) (hx : x ∈ t) (hy : y ∈ t) :
    g (max x y) = max (g x) (g y) := h.map_max hx hy

theorem citePreserve (h : Monotone g) : g (min x y) = min (g x) (g y) := h.map_min

theorem citeReverse (h : Antitone g) : g (max x y) = min (g x) (g y) := h.map_max

theorem unfinishedSplit (y x : α) : max x y = x ∧ y ≤ x ∨ max x y = y ∧ x < y := by
  sorry

theorem unfinishedMove (z x y : α) : max (max x y) z = max (max x z) y := by
  sorry

theorem unfinishedLocal (h : MonotoneOn g t) (hx : x ∈ t) (hy : y ∈ t) :
    g (min x y) = min (g x) (g y) := by sorry

theorem unfinishedPreserve (h : Monotone g) : g (max x y) = max (g x) (g y) := by sorry

theorem unfinishedReverse (h : Antitone g) : g (min x y) = max (g x) (g y) := by sorry

-- The equality case belongs to the other branch.
theorem otherBoundary (y x : α) : min x y = x ∧ x < y ∨ min x y = y ∧ y ≤ x := by
  grind

theorem otherRelation (y x : α) :
    min x y = x ∧ x ≤ y ∨ min x y = y ∧ @LT.lt α ⟨fun _ _ => True⟩ y x := by
  rcases min_cases x y with h | h
  · exact .inl h
  · exact .inr ⟨h.1, trivial⟩

theorem extraSplit (y x : α) (_h : x ≤ y) : min x y = x ∧ x ≤ y ∨ min x y = y ∧ y < x := by
  grind

theorem otherInner (z x y : α) :
    min (@Min.min α ⟨fun _ _ => min x y⟩ x y) z = min (min x z) y :=
  min_right_comm x y z

theorem extraMove (z x y : α) (_h : x ≤ y) : min (min x y) z = min (min x z) y := by
  rw [min_assoc, min_comm y, ← min_assoc]

theorem otherInput (h : Monotone g) :
    g (@Max.max α ⟨fun _ _ => max x y⟩ x y) = max (g x) (g y) := h.map_max

theorem otherOutput (h : Monotone g) :
    g (max x y) = @Max.max β ⟨fun _ _ => max (g x) (g y)⟩ (g x) (g y) := h.map_max

theorem otherOrders (h : Monotone (α := OrderDual α) (β := OrderDual β) g) :
    g (max x y) = max (g x) (g y) := h.map_min

theorem otherDirection (h : Monotone (α := OrderDual α) g) :
    g (min x y) = max (g x) (g y) := h.map_max

theorem extraMap (h : Monotone g) (_r : x ≤ y) : g (max x y) = max (g x) (g y) := h.map_max

theorem reversedImages (h : Antitone g) : g (max x y) = min (g y) (g x) := by
  rw [h.map_max, min_comm]

theorem swappedMembers (h : MonotoneOn g t) (hy : y ∈ t) (hx : x ∈ t) :
    g (max x y) = max (g x) (g y) := h.map_max hx hy

theorem otherMembership (h : MonotoneOn g t)
    (hx : @Membership.mem α (Set α) ⟨fun _ _ => x ∈ t⟩ t x) (hy : y ∈ t) :
    g (max x y) = max (g x) (g y) := h.map_max hx hy

theorem restrictedReverse (h : AntitoneOn g t) (hx : x ∈ t) (hy : y ∈ t) :
    g (max x y) = min (g x) (g y) := h.map_max hx hy

end ExtremumLawChecks
