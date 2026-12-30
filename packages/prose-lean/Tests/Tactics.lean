import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Ring.Nat

theorem directPair (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) : a + c ≤ b + d :=
  Nat.add_le_add ab cd

theorem appliedPair (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) : a + c ≤ b + d := by
  apply Nat.add_le_add <;> assumption

theorem congrPair (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) : a + c ≤ b + d := by
  gcongr

theorem omegaPair (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) : a + c ≤ b + d := by
  omega

theorem congrRight (a b k : Nat) (ab : a ≤ b) : a + k ≤ b + k := by gcongr

theorem congrLeft (a b k : Nat) (ab : a ≤ b) : k + a ≤ k + b := by gcongr

theorem fakeRule (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d)
    (add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d) :
    a + c ≤ b + d := add_le_add ab cd

theorem mathlibRight (a b k : Nat) (ab : a ≤ b) : a + k ≤ b + k := add_le_add_left ab k

theorem mathlibLeft (a b k : Nat) (ab : a ≤ b) : k + a ≤ k + b := add_le_add_right ab k

theorem givenRefl (a b k : Nat) (ab : a ≤ b) (kk : k ≤ k) : a + k ≤ b + k :=
  Nat.add_le_add ab kk
