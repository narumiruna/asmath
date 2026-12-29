import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Disjoint

theorem lub (s : Set Nat) (x : Nat) (h : IsLUB s x) : IsLUB s x := h

theorem glb (s : Set Nat) (x : Nat) (h : IsGLB s x) : IsGLB s x := h

section
local notation:max "IsLUB" => IsGLB

theorem redirected (s : Set Nat) (x : Nat) (h : IsGLB s x) : IsLUB s x := h

theorem escaped (s : Set Nat) (x : Nat) (h : «IsLUB» s x) : «IsLUB» s x := h
end

namespace Demo

def IsLUB (_s : Set Nat) (_x : Nat) : Prop := True

theorem custom (s : Set Nat) (x : Nat) : IsLUB s x := trivial

end Demo

theorem singleOrder {A : Type} [SemilatticeInf A] [OrderBot A]
    (a b : A) (h : Disjoint a b) : Disjoint a b := h

theorem competingOrder {A : Type} [SemilatticeInf A] [PartialOrder A] [OrderBot A]
    (a b : A) (h : Disjoint a b) : Disjoint a b := h

theorem competingMeet {A : Type} [SemilatticeInf A] [OrderBot A] [Min A]
    (a b : A) (h : Disjoint a b) : Disjoint a b := h

theorem extraClass {A : Type} [SemilatticeInf A] [OrderBot A] [Inhabited A]
    (a b : A) (h : Disjoint a b) : Disjoint a b := h
