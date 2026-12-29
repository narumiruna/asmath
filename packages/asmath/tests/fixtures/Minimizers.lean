import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Order.LocalExtr

variable {X : Type*}

def minimizers (f : X → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ IsMinOn f S x}

theorem eq_of_mem_minimizers
    {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ minimizers f S)
    (hy : y ∈ minimizers f S) :
    f x = f y :=
  le_antisymm (hx.2 hy.1) (hy.2 hx.1)

example : (0 : ℝ) ∈ minimizers (fun x => x ^ 2) Set.univ := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro y _
  simpa using sq_nonneg y
