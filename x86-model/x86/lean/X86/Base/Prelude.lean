







  le : α → α → Bool
  lt : α → α → Bool
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Boolean comparisons, for use in definitions. -/
/-- A decidable order, as tests that return `Bool`. -/
@[expose] public section
@[simp] theorem leb_iff {a b : Nat} : (a ≤ᵇ b) = true ↔ a ≤ b := decide_eq_true_iff
@[simp] theorem ltb_iff {a b : Nat} : (a <ᵇ b) = true ↔ a < b := decide_eq_true_iff
attribute [default_instance] compareNat
class Compare (α : Type) where
end X86
instance compareInt : Compare Int := ⟨fun a b => decide (a < b), fun a b => decide (a ≤ b)⟩
instance compareNat : Compare Nat := ⟨fun a b => decide (a < b), fun a b => decide (a ≤ b)⟩
module
namespace X86
scoped infix:50 " <ᵇ " => Compare.lt
scoped infix:50 " ≤ᵇ " => Compare.le
