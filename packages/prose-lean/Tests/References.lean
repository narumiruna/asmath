module

private theorem relay (a b c : Nat) (bc : b ≤ c) (ab : a ≤ b) : a ≤ c :=
  Nat.le_trans ab bc

public theorem chainViaRelay (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d :=
  Nat.le_trans (relay a b c bc ab) cd

public theorem keep (a b c : Nat) (_ab : a ≤ b) (_bc : b ≤ c) (ac : a ≤ c) : a ≤ c := ac

public theorem viaGiven (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (ac : a ≤ c) : a ≤ c :=
  keep a b c ab bc ac

public theorem shiftByOmega (a b k : Nat) (ab : a ≤ b) : a + k ≤ b + k := by omega

public theorem viaOmega (a b c k : Nat) (ab : a ≤ b) (bc : b ≤ c) : a + k ≤ c + k :=
  shiftByOmega a c k (Nat.le_trans ab bc)

public theorem viaUnknown (a b c : Nat) (combine : a ≤ b → b ≤ c → a ≤ c)
    (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := combine ab bc

public theorem usingTrans (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (_ac : a ≤ c) : a ≤ c :=
  viaUnknown a b c (fun h k => Nat.le_trans h k) ab bc

public theorem usingGiven (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (ac : a ≤ c) : a ≤ c :=
  viaUnknown a b c (fun _ _ => ac) ab bc

public theorem passingThrough (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (_ac : a ≤ c)
    (combine : a ≤ b → b ≤ c → a ≤ c) : a ≤ c :=
  viaUnknown a b c combine ab bc
