












    (h : ∀ ε : ℚ, z < ε → ∃ N, ∀ m n, Nat.ble N m = true → Nat.ble N n = true → -(ε : K) ≤ s m + -s n ∧ s m + -s n ≤ ε) :
    (z : K) < x := by
    exact (abs_le.2 (hN j N (Nat.ble_eq_true_of_le hj) (Nat.ble_eq_true_of_le le_rfl))).trans_lt h1
    obtain ⟨N, hN⟩ := h ε (Rat.cast_pos.1 h0)
    obtain ⟨ε, h0, h1⟩ := exists_rat_btwn he
    refine ⟨N, fun j hj => ?_⟩
    rw [sub_eq_add_neg]
    ∃ y, ∀ ε : ℚ, z < ε → ∃ N, ∀ n, Nat.ble N n = true → -(ε : K) ≤ s n + -y ∧ s n + -y ≤ ε := by
  exact abs_le.1 (hN n (Nat.le_of_ble_eq_true l)).le
  exact lt_of_le_of_ne (not_lt.1 n) (left_ne_zero_of_mul_eq_one h).symm
  exact mul_lt_mul_of_pos_right k h
  have c : IsCauSeq abs s := fun e he => by
  obtain rfl := zero_of hz
  obtain ⟨y, hy⟩ := CauSeq.complete (⟨s, c⟩ : CauSeq K abs)
  refine ⟨y, fun ε hε => (hy ε (Rat.cast_pos.2 hε)).imp fun N hN n l => ?_⟩
  rw [one_of ho, Rat.cast_one, mul_inv_cancel₀ (h.elim ne_of_lt ne_of_gt)]
  rw [one_of ho, Rat.cast_one] at h
  rw [zero_of hz, Rat.cast_zero] at h
  rw [zero_of hz, Rat.cast_zero] at h
  rw [zero_of hz, Rat.cast_zero] at n ⊢
  rw [← sub_eq_add_neg]
-- Copyright 2026 Anthropic PBC
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
-- SPDX-License-Identifier: Apache-2.0
/-! `z` and `o` are 0 and 1, however they are written. -/
/-! The laws of `OrderedField`, `Archimedean` and `Complete` in antt's library `reals`, of a linearly ordered field of Mathlib.
end
end
end FieldLink
import Mathlib
Link.Field builds the instances from them. -/
namespace FieldLink
omit [Field K] [IsStrictOrderedRing K] in
omit [IsStrictOrderedRing K] in
omit [IsStrictOrderedRing K] in
omit [LinearOrder K] [IsStrictOrderedRing K] in
section
section
theorem add_assoc (x y z : K) : x + y + z = x + (y + z) := _root_.add_assoc x y z
theorem add_comm (x y : K) : x + y = y + x := _root_.add_comm x y
theorem add_lt_add (x y z : K) : x < y ↔ x + z < y + z := (add_lt_add_iff_right z).symm
theorem add_neg (hz : ∀ q, q + z = q) (x : K) : x + -x = (z : K) := by rw [zero_of hz, Rat.cast_zero, add_neg_cancel]
theorem add_zero (hz : ∀ q, q + z = q) (x : K) : x + (z : K) = x := by rw [zero_of hz, Rat.cast_zero, _root_.add_zero]
theorem archimedean [Archimedean K] (x y : K) (h : x < y) : ∃ q : ℚ, x < q ∧ q < y := exists_rat_btwn h
theorem complete [Archimedean K] [CauSeq.IsComplete K abs] (hz : ∀ q, q + z = q) (s : ℕ → K)
theorem le_antisymm (x y : K) (h : x ≤ y) (k : y ≤ x) : x = y := _root_.le_antisymm h k
theorem le_iff (x y : K) : x ≤ y ↔ ¬ y < x := not_lt.symm
theorem le_min (x y z : K) : z ≤ min x y ↔ z ≤ x ∧ z ≤ y := le_min_iff
theorem lt_cotrans (x y z : K) (h : x < y) : x < z ∨ z < y := (lt_or_ge x z).imp_right fun k => k.trans_lt h
theorem lt_irrefl (x : K) : ¬ x < x := _root_.lt_irrefl x
theorem lt_trans (x y z : K) (h : x < y) (k : y < z) : x < z := h.trans k
theorem max_le (x y z : K) : max x y ≤ z ↔ x ≤ z ∧ y ≤ z := max_le_iff
theorem mul_add (x y z : K) : x * (y + z) = x * y + x * z := _root_.mul_add x y z
theorem mul_assoc (x y z : K) : x * y * z = x * (y * z) := _root_.mul_assoc x y z
theorem mul_comm (x y : K) : x * y = y * x := _root_.mul_comm x y
theorem mul_inv (hz : ∀ q, q + z = q) (ho : ∀ q, q * o = q) (x : K) (h : x < (z : K) ∨ (z : K) < x) : x * x⁻¹ = (o : K) := by
theorem mul_lt_mul (hz : ∀ q, q + z = q) (x y w : K) (h : (z : K) < w) (k : x < y) : x * w < y * w := by
theorem mul_one (ho : ∀ q, q * o = q) (x : K) : x * (o : K) = x := by rw [one_of ho, Rat.cast_one, _root_.mul_one]
theorem one_of (ho : ∀ q, q * o = q) : o = 1 := (one_mul o).symm.trans (ho 1)
theorem pos_of_mul (hz : ∀ q, q + z = q) (ho : ∀ q, q * o = q) (x y : K) (h : x * y = (o : K)) (n : ¬ x < (z : K)) :
theorem rat_add (p q : ℚ) : ((p + q : ℚ) : K) = p + q := Rat.cast_add p q
theorem rat_lt (p q : ℚ) : p < q ↔ (p : K) < q := Rat.cast_lt.symm
theorem rat_mul (p q : ℚ) : ((p * q : ℚ) : K) = p * q := Rat.cast_mul p q
theorem zero_of (hz : ∀ q, q + z = q) : z = 0 := (zero_add z).symm.trans (hz 0)
universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z o : ℚ}
