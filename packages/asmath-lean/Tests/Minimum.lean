import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.LocalExtr

def bestPoints {X : Type*} (f : X → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ IsMinOn f S x}

theorem minimumValue {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ bestPoints f S) (hy : y ∈ bestPoints f S) : f x = f y :=
  le_antisymm (hx.2 hy.1) (hy.2 hx.1)

theorem renamedMinimum {A : Type*} {T : Set A} {g : A → ℝ} {p q : A}
    (hq : q ∈ bestPoints g T) (hp : p ∈ bestPoints g T) : g p = g q := by
  exact le_antisymm (hp.2 hq.1) (hq.2 hp.1)

theorem swappedMinimum {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ bestPoints f S) (hy : y ∈ bestPoints f S) : f y = f x :=
  le_antisymm (hy.2 hx.1) (hx.2 hy.1)

theorem givenMinimum {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (_hx : x ∈ bestPoints f S) (_hy : y ∈ bestPoints f S) (h : f x = f y) : f x = f y := h

theorem sameGoal {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ bestPoints f S) (hy : y ∈ bestPoints f S) (_h : f x = f y) : f x = f y :=
  le_antisymm (hx.2 hy.1) (hy.2 hx.1)

lemma byReference {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ bestPoints f S) (hy : y ∈ bestPoints f S) : f x = f y :=
  minimumValue hx hy

def peakPoints {X : Type*} (f : X → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ IsMaxOn f S x}

theorem maximumValue {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ peakPoints f S) (hy : y ∈ peakPoints f S) : f x = f y :=
  le_antisymm (hy.2 hx.1) (hx.2 hy.1)

-- Keep the same predicates and proof shape, but reverse the order on ℝ.
def dualBestPoints {X : Type*} (f : X → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ @IsMinOn X ℝ (OrderDual.instPreorder ℝ) f S x}

theorem dualMinimum {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ dualBestPoints f S) (hy : y ∈ dualBestPoints f S) : f x = f y :=
  @le_antisymm ℝ (OrderDual.instPartialOrder ℝ) (f x) (f y) (hx.2 hy.1) (hy.2 hx.1)
