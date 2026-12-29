import Mathlib.Order.MinMax

namespace DiagonalChecks

-- Each instance is active only in its own section.
section
local instance peakTwice {Point : Type*} [cmp : LinearOrder Point] :
    Std.IdempotentOp (α := Point) max :=
  ⟨max_self⟩
end

section
local instance troughTwice {Item : Type*} [ord : LinearOrder Item] :
    Std.IdempotentOp (α := Item) min :=
  ⟨fun x => min_self x⟩
end

section
local instance peakBySelection {Point : Type*} [cmp : LinearOrder Point] :
    Std.IdempotentOp (α := Point) max :=
  ⟨fun x => max_eq_left (le_refl x)⟩
end

variable {α : Type*}

theorem firstProjection [LinearOrder α] : Std.IdempotentOp (fun (x _ : α) => x) :=
  ⟨fun _ => rfl⟩

-- Intentional overlap: the extra Max need not agree with the linear order.
set_option linter.overlappingInstances false in
theorem unrelatedMax [LinearOrder α] [other : Max α] (diag : ∀ x, @Max.max α other x x = x) :
    Std.IdempotentOp (@Max.max α other) :=
  ⟨diag⟩

variable [LinearOrder α]

-- Keep the carrier α, but take the operation from the reverse order.
theorem reversedPeak :
    Std.IdempotentOp (@Max.max α (inferInstance : Max (OrderDual α))) :=
  ⟨fun x => max_self (α := OrderDual α) x⟩

theorem peakAssumed (h : Std.IdempotentOp (α := α) max) :
    Std.IdempotentOp (α := α) max :=
  h

theorem peakIndependent (_h : Std.IdempotentOp (α := α) max) :
    Std.IdempotentOp (α := α) max :=
  ⟨max_self⟩

theorem peakCommutes : Std.Commutative (α := α) max :=
  ⟨max_comm⟩

theorem peakUnfinished : Std.IdempotentOp (α := α) max := by
  sorry

end DiagonalChecks
