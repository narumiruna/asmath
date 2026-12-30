import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

theorem demo (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := le_trans h₁ h₂

theorem reordered {α : Type} [Preorder α] (x y z : α) (yz : y ≤ z) (xy : x ≤ y) : x ≤ z := by
  exact le_trans xy yz

theorem dotted (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := ab.trans bc

theorem calculation (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := by
  calc
    a ≤ b := ab
    _ ≤ c := bc

theorem given (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (ac : a ≤ c) : a ≤ c := ac

theorem shadowed (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c)
    (le_trans : a ≤ b → b ≤ c → a ≤ c) : a ≤ c := le_trans ab bc

theorem nested (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d :=
  le_trans (le_trans ab bc) cd

theorem nestedRight (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d :=
  le_trans ab (le_trans bc cd)

theorem balanced (a b c d e : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) : a ≤ e :=
  le_trans (le_trans ab bc) (le_trans cd de)

theorem longCalc (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d := by
  calc
    a ≤ b := ab
    _ ≤ c := bc
    _ ≤ d := cd

theorem hiddenLeft (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (combine : a ≤ b → b ≤ c → a ≤ c) : a ≤ d := le_trans (combine ab bc) cd

theorem hiddenRight (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (combine : b ≤ c → c ≤ d → b ≤ d) : a ≤ d := le_trans ab (combine bc cd)

theorem byHave (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d := by
  have ac : a ≤ c := le_trans ab bc
  exact le_trans ac cd
