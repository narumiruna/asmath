import Mathlib.Data.Set.Disjoint
import Mathlib.Logic.Function.Conjugate
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Monotone.Defs

def A : Set Nat := {0, 1}
def B : Set Nat := {1}
def f (n : Nat) := n + 1
def g (n : Nat) := n - 1
def h (n : Nat) := n + 2

-- The image of A under f contains B, but also contains 2.
#check Set.InjOn f A
#check Set.SurjOn f A B
#check Set.SurjOn (t := B) (s := A) (f := f)
#check Set.BijOn f A B
#check Set.LeftInvOn g f A
#check Set.RightInvOn g f B
#check Set.InvOn g f A B
#check Disjoint A B
#check Function.Bijective f
#check Function.Semiconj f g h

#check Monotone f
#check Antitone f
#check StrictMono f
#check StrictAnti f
#check MonotoneOn f A
#check AntitoneOn f A
#check StrictMonoOn f A
#check StrictAntiOn f A

#check BddAbove A
#check IsLeast A 0
#check IsGreatest A 1
#check IsCofinal A
#check IsCofinalFor A B

theorem onto (u : Nat → Nat) (S T : Set Nat) (p : Set.BijOn u S T) : Set.SurjOn u S T := p.2.2
