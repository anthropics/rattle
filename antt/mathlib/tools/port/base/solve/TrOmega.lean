-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

prelude
import Init.Omega
import TrLogic
/-! What antt's omega has to know of Lean's orders and operations on ℕ and ℤ. -/
set_option autoImplicit false

/-- The native order. By hand in base. -/
axiom TrBase.Le (a b : Nat) : Prop
axiom TrBase.Le.of_ble (a b : Nat) (h : Nat.ble a b = true) : TrBase.Le a b
axiom TrBase.Le.ble {a b : Nat} (h : TrBase.Le a b) : Nat.ble a b = true

namespace Arith
open TrBase
theorem le_out {a b : Nat} (h : a ≤ b) : Le a b := .of_ble a b (Nat.ble_eq_true_of_le h)
theorem le_in {a b : Nat} (h : Le a b) : a ≤ b := Nat.le_of_ble_eq_true h.ble
theorem lt_out {a b : Nat} (h : a < b) : Le a.succ b := le_out h
theorem lt_in {a b : Nat} (h : Le a.succ b) : a < b := le_in h
theorem not_le_out {a b : Nat} (h : ¬ a ≤ b) : Le b.succ a := le_out (Nat.lt_of_not_le h)
theorem not_lt_out {a b : Nat} (h : ¬ a < b) : Le b a := le_out (Nat.le_of_not_lt h)
theorem mod_is (a b : Nat) : a % b = Nat.modCore a b := (Nat.modCore_eq_mod a b).symm
theorem pred_is (a : Nat) : a.pred = a - 1 := rfl
theorem min_is (a b : Nat) : min a b = a - (a - b) :=
  (Nat.le_total a b).elim (fun h => by rw [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]; rfl) fun h => by
    rw [Nat.min_eq_right h]; exact (Nat.sub_eq_of_eq_add (Nat.add_sub_of_le h).symm).symm
theorem max_is (a b : Nat) : max a b = a + (b - a) :=
  (Nat.le_total a b).elim (fun h => by rw [Nat.max_eq_right h, Nat.add_sub_of_le h]) fun h => by rw [Nat.max_eq_left h, Nat.sub_eq_zero_of_le h]; rfl
theorem dvd_out {a b : Nat} (h : a ∣ b) : Nat.modCore b a = 0 := (Nat.modCore_eq_mod b a).trans (Nat.mod_eq_zero_of_dvd h)
theorem dvd_in {a b : Nat} (h : Nat.modCore b a = 0) : a ∣ b := Nat.dvd_of_mod_eq_zero ((mod_is b a).trans h)
theorem not_dvd_out {a b : Nat} (h : ¬ a ∣ b) : Nat.modCore b a ≠ 0 := fun e => h (dvd_in e)

theorem fin_le_out {n : Nat} {a b : Fin n} (h : a ≤ b) : Le a.val b.val := le_out h
