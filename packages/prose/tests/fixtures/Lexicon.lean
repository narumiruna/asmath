import Optimlib.Algorithm.BranchAndBound

-- Set.Operations is a transitive Mathlib import.
theorem keepMap (f : ℕ → ℕ) (s t : Set ℕ) (h : Set.MapsTo f s t) :
    Set.MapsTo f s t := h

theorem keepAgreement (f g : ℕ → ℕ) (s : Set ℕ) (h : Set.EqOn f g s) :
    Set.EqOn f g s := h

theorem keepCover (t : Optimlib.BranchTree ℕ) (S : Set ℕ)
    (h : Optimlib.BranchTree.Covers t S) : Optimlib.BranchTree.Covers t S := h

def f (_ : ℕ) : ℕ := 1
def g (x : ℕ) : ℕ := x
def A : Set ℕ := {0}
def B : Set ℕ := {1}
def u : Optimlib.BranchTree ℕ := .point 0

#check Set.MapsTo f A B
#check Set.MapsTo (t := B) (s := A) (f := f)
#check Set.MapsTo f B A
#check Set.EqOn f g A
#check Set.EqOn (s := A) (f₂ := g) (f₁ := f)
#check Optimlib.BranchTree.Covers u A
#check Optimlib.BranchTree.Covers (S := A) (t := u)

-- Swapping the two sets would still pass a slot check, but changes the truth value.
example : Set.MapsTo f A B := by
  intro x _
  rfl

example : ¬ Set.MapsTo f B A := by
  intro h
  exact Nat.one_ne_zero (h (show 1 ∈ B from rfl))
