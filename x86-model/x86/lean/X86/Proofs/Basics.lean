







  ext _ _ fun j => by rw [get_set']; split <;> simp [*]
  ext _ _ fun j => by simp only [get_set]; split <;> rfl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Facts about tables. -/
@[expose] public section
end X86.Table
module
namespace X86.Table
public import X86.Base.Table
theorem get_set' : (t.set k a).get j = if j = k then a else t.get j := by simp [get_set]
theorem get_set_self : (t.set k a).get k = a := by simp [get_set]
theorem set_get : t.set k (t.get k) = t :=
theorem set_set : (t.set k a).set k b = t.set k b :=
variable {κ α : Type} [DecidableEq κ] [Hashable κ] (t : Table κ α) (k j : κ) (a b : α)
