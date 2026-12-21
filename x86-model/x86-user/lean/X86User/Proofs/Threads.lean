-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.UserMachine

/-! Facts about the list of threads. -/

@[expose] public section
namespace X86.User.Threads
variable {I : Interface} {κ : Type} (t : Threads I κ) (k j : Nat) (a b : Thread I κ)

theorem get_nil : get ([] : Threads I κ) k = .absent := rfl

theorem get_set' : (t.set k a).get j = if j = k then a else t.get j := by
  fun_induction set t k a generalizing j <;> cases j <;> simp [get, *]

theorem get_set : (t.set k a).get j = if j == k then a else t.get j := by simp [get_set']

theorem get_set_self : (t.set k a).get k = a := by simp [get_set']

theorem set_set : (t.set k a).set k b = t.set k b := by
  fun_induction set t k a <;> simp [set, *]

theorem length_set : (t.set k a).length = max t.length (k + 1) := by
  fun_induction set t k a <;> simp [*] <;> omega

theorem get_eq : t.get k = t[k]?.getD .absent := by
  fun_induction get t k <;> simp [*]

variable {t k}

theorem get_past (past : t.length ≤ k) : t.get k = .absent := by simp [get_eq, past]

theorem lt_length (present : t.get k ≠ .absent) : k < t.length :=
  Nat.lt_of_not_le fun past => present (get_past past)

theorem length_set_of (present : t.get k ≠ .absent) : (t.set k a).length = t.length := by
