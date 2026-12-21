-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib

/-! The laws of `OrderedField`, `Archimedean` and `Complete` in antt's library `reals`, of a linearly ordered field of Mathlib.
Link.Field builds the instances from them. -/

namespace FieldLink
universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z o : ℚ}

/-! `z` and `o` are 0 and 1, however they are written. -/
theorem zero_of (hz : ∀ q, q + z = q) : z = 0 := (zero_add z).symm.trans (hz 0)
theorem one_of (ho : ∀ q, q * o = q) : o = 1 := (one_mul o).symm.trans (ho 1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
section
theorem add_assoc (x y z : K) : x + y + z = x + (y + z) := _root_.add_assoc x y z
theorem add_comm (x y : K) : x + y = y + x := _root_.add_comm x y
theorem mul_assoc (x y z : K) : x * y * z = x * (y * z) := _root_.mul_assoc x y z
theorem mul_comm (x y : K) : x * y = y * x := _root_.mul_comm x y
theorem mul_add (x y z : K) : x * (y + z) = x * y + x * z := _root_.mul_add x y z
theorem add_zero (hz : ∀ q, q + z = q) (x : K) : x + (z : K) = x := by rw [zero_of hz, Rat.cast_zero, _root_.add_zero]
theorem add_neg (hz : ∀ q, q + z = q) (x : K) : x + -x = (z : K) := by rw [zero_of hz, Rat.cast_zero, add_neg_cancel]
theorem mul_one (ho : ∀ q, q * o = q) (x : K) : x * (o : K) = x := by rw [one_of ho, Rat.cast_one, _root_.mul_one]
end

omit [IsStrictOrderedRing K] in
theorem mul_inv (hz : ∀ q, q + z = q) (ho : ∀ q, q * o = q) (x : K) (h : x < (z : K) ∨ (z : K) < x) : x * x⁻¹ = (o : K) := by
  rw [zero_of hz, Rat.cast_zero] at h
  rw [one_of ho, Rat.cast_one, mul_inv_cancel₀ (h.elim ne_of_lt ne_of_gt)]

omit [IsStrictOrderedRing K] in
theorem pos_of_mul (hz : ∀ q, q + z = q) (ho : ∀ q, q * o = q) (x y : K) (h : x * y = (o : K)) (n : ¬ x < (z : K)) :
    (z : K) < x := by
  rw [zero_of hz, Rat.cast_zero] at n ⊢
  rw [one_of ho, Rat.cast_one] at h
  exact lt_of_le_of_ne (not_lt.1 n) (left_ne_zero_of_mul_eq_one h).symm
