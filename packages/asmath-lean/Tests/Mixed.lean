import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

theorem shifted (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a + 1 ≤ d + 1 :=
  Nat.add_le_add_right (le_trans (le_trans ab bc) cd) 1

theorem shiftedLeft (a b k : Nat) (ab : a ≤ b) : k + a ≤ k + b :=
  Nat.add_le_add_left ab k

theorem givenSum (a d : Nat) (h : a + 1 ≤ d + 1) : a + 1 ≤ d + 1 := h

theorem addedTwice (a b k : Nat) (h : a ≤ b) : a + (k + 2) ≤ b + (k + 2) :=
  Nat.add_le_add_right h (k + 2)

theorem insideChain (a b c k : Nat) (ab : a ≤ b) (bc : b ≤ c) : a + k ≤ c + k :=
  le_trans (Nat.add_le_add_right ab k) (Nat.add_le_add_right bc k)

theorem opaqueSum (a b k : Nat) (ab : a ≤ b) (move : a ≤ b → a + k ≤ b + k) :
    a + k ≤ b + k := move ab

theorem independentSums (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) : a + c ≤ b + d :=
  Nat.add_le_add ab cd

theorem pairChain (a b c x y k : Nat) (xy : x ≤ y) (bc : b ≤ c) (ab : a ≤ b) :
    a + (x + k) ≤ c + (y + k) :=
  Nat.add_le_add (le_trans ab bc) (Nat.add_le_add_right xy k)

theorem pairGiven (a b c d : Nat) (h : a + c ≤ b + d) : a + c ≤ b + d := h

theorem pairGap (a b x y : Nat) (ab : a ≤ b) (p : True) (getXY : True → x ≤ y) :
    a + x ≤ b + y := Nat.add_le_add ab (getXY p)

section
local instance : HAdd Nat Nat Nat := ⟨Nat.mul⟩
theorem productNotation (a b k : Nat) (h : a + k ≤ b + k) : a + k ≤ b + k := h
end

section
local instance : OfNat Nat 1 := ⟨Nat.zero⟩
theorem customOne (a b : Nat) (h : a + 1 ≤ b + 1) : a + 1 ≤ b + 1 := h
end

abbrev N := Nat

theorem customOrder : @LE.le N ⟨fun _ _ => True⟩ (1 : Nat) (0 : Nat) := True.intro

theorem ordinaryOrder (a b c : N) (ab : a ≤ b) (bc : b ≤ c) : a ≤ c :=
  Nat.le_trans ab bc
