set_option doc.verso true

/-- Prose: $`x` is at least $`lo` and $`x` is at most $`hi`. -/
def InRange (lo hi x : Nat) : Prop := lo ≤ x ∧ x ≤ hi

/-- Prose: $`n` is a decimal digit. -/
abbrev IsDigit (n : Nat) : Prop := InRange 0 9 n

theorem digit_of_bounds (n : Nat) (h g : InRange (x := n) (hi := 9) (lo := 0)) : IsDigit n :=
  ⟨h.1, g.2⟩

variable (k x : Nat) (v : Vector Nat 1)
#check InRange (x := k + 1) (hi := 9) (lo := 0)
#check InRange 0 9 (k + 1)
#check digit_of_bounds

theorem shadow (InRange : Nat → Nat → Nat → Prop) (h : InRange 0 9 7) : InRange 0 9 7 := h
#check shadow

#check InRange 0 0xFF
#check InRange 0 v[0]
#check InRange x 9
#check InRange 0
#check InRange (hi := 9) (lo := 0)
def digitPredicate : Nat → Prop := InRange 0 9
#check digitPredicate

/-- Prose: $`a` is at most $`b`. -/
def AtMost {α : Type} [LE α] (a b : α) : Prop := a ≤ b
#check AtMost
#check AtMost (b := 9) (a := k)
#check AtMost k

/-- Prose: $`n` has decimal representation $`s`. -/
def HasText (n : Nat) (s : String := "") : Prop := toString n = s
#check HasText
#check HasText 7
#check HasText 7 ""
#check HasText 7 "7"

/-- Prose: twice $`n`. -/
def twice (n : Nat) : Nat := n + n
def answer : Nat := twice 21
#check twice 21
#check answer
#check (twice)

namespace Other
/-- Prose: $`x` lies in $`(lo, hi)`. -/
def InRange (x lo hi : Nat) : Prop := lo < x ∧ x < hi
end Other

#check Other.InRange (hi := 9) (x := k) (lo := 0)
