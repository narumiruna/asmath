import Mathlib.Data.Nat.Basic

theorem spare (a b c d e f : Nat) (ab : a ≤ b) (cd : c ≤ d) (_ef : e ≤ f) :
    a + c ≤ b + d := by omega

theorem haveResult (a b c d : Nat) (_ab : a ≤ b) (_cd : c ≤ d) (sum : a + c ≤ b + d) :
    a + c ≤ b + d := by omega

theorem cross (a b c d : Nat) (ad : a ≤ d) (cb : c ≤ b) : a + c ≤ b + d := by omega

theorem path (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := by omega

theorem offset (a b c k : Nat) (ab : a ≤ b) (bc : b ≤ c) : a + k ≤ c + k := by omega

theorem twoPaths (a b c d : Nat) (ab : a ≤ b) (bd : b ≤ d) (_ac : a ≤ c) (_cd : c ≤ d) :
    a ≤ d := by omega

theorem scaled (a b : Nat) (ab : a ≤ b) : a + a ≤ b + b := by omega

theorem divide (a b : Nat) (h : a + a ≤ b + b) : a ≤ b := by omega

theorem roundDown (a b : Nat) (h : a + a ≤ b + b + 1) : a ≤ b := by omega

theorem weighted (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) : a + a + c ≤ b + b + d := by omega

theorem larger (a b : Nat) (ab : a ≤ b) : a ≤ b + 2 := by omega

theorem reverseDouble (a b : Nat) (ab : a + a ≤ b + b + 1) : a + a + a ≤ b + b + b := by omega

theorem nestedOmega (a b c k : Nat) (ab : a ≤ b) (bc : b ≤ c) : a + k ≤ c + k := by
  have ac : a ≤ c := by omega
  exact Nat.add_le_add_right ac k

theorem bothOmega (a b c x y z : Nat) (ab : a ≤ b) (bc : b ≤ c) (xy : x ≤ y) (yz : y ≤ z) :
    a + x ≤ c + z := by
  have ac : a ≤ c := by omega
  have xz : x ≤ z := by omega
  exact Nat.add_le_add ac xz

theorem omegaUsesHave (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d := by
  have ac : a ≤ c := Nat.le_trans ab bc
  clear ab bc
  omega

theorem hiddenInput (a b c : Nat) (p : True) (step : True → a ≤ b) (bc : b ≤ c) : a ≤ c := by
  have ab := step p
  omega
