-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
open Filter Topology

/-! Mathlib's functions on ℝ, each as the only one with a short list of properties. Link.Real gives the functions of antt's
library `reals` and their facts, so the two are equal. The facts are stated over bare operations that `Ops` says are Mathlib's. -/

namespace RealLink

theorem hasDerivAt_of_sq (f : ℝ → ℝ) (a : ℝ)
    (hb : ∀ h : ℝ, |h| ≤ 1 / 2 → |f h - f 0 - h * a| ≤ 2 * (h * h)) : HasDerivAt f a 0 := by
  refine HasDerivAt.of_isLittleO ?_
  have h2 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h := Asymptotics.isLittleO_pow_id Nat.one_lt_two
  have h3 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h - 0 :=
    h2.congr_right (fun h => (sub_zero h).symm)
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 2 ?_) h3
  have hp : (0 : ℝ) < 1 / 2 := one_half_pos
  refine (Metric.eventually_nhds_iff.2 ⟨1 / 2, hp, fun h hh => ?_⟩)
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, smul_eq_mul, abs_of_nonneg (sq_nonneg h), pow_two]
  exact hb h hh.le

theorem hasDerivAt_shift {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (x : ℝ) :
    HasDerivAt (fun y => f (y - x)) a x :=
  HasDerivAt.comp_sub_const x x (by rw [sub_self]; exact hd)

theorem const_of_hasDerivAt {g : ℝ → ℝ} (hg : ∀ x, HasDerivAt g 0 x) (x : ℝ) : g x = g 0 :=
  is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0

theorem exp_zero' (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
    e 0 = 1 := by
  have h1 := hadd 0 0
  have h2 := hlow 0
  rw [add_zero] at h1 h2
  have h3 : e 0 ≠ 0 := (lt_of_lt_of_le one_pos h2).ne'
  exact (mul_left_cancel₀ h3 ((mul_one _).trans h1)).symm

theorem exp_upper (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
    (h : ℝ) (h1 : -(1 / 2) ≤ h) (h2 : h ≤ 1 / 2) : e h ≤ 1 + h + 2 * (h * h) := by
  have a1 : e h * e (-h) = 1 := by rw [← hadd, add_neg_cancel, exp_zero' e hadd hlow]
  have a2 : 0 ≤ e h := le_trans (by linarith) (hlow h)
  have a3 : e h * (1 + -h) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (hlow (-h)) a2) a1.le
  have a4 : 0 ≤ (h * h) * (1 - 2 * h) := mul_nonneg (mul_self_nonneg h) (by linarith)
  have a5 : (1 + h + 2 * (h * h)) * (1 + -h) = 1 + (h * h) * (1 - 2 * h) := by ring
  have a6 : 0 < 1 + -h := by linarith
  exact le_of_mul_le_mul_right (le_trans a3 (le_trans (le_add_of_nonneg_right a4) a5.ge)) a6

theorem exp_deriv_zero (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
    HasDerivAt e 1 0 := by
  refine hasDerivAt_of_sq e 1 (fun h hh => ?_)
  have b1 := exp_upper e hadd hlow h (abs_le.1 hh).1 (abs_le.1 hh).2
  have b2 := hlow h
  have b3 : 0 ≤ e h - 1 - h := by linarith
  rw [exp_zero' e hadd hlow, mul_one, abs_of_nonneg b3]
  linarith

theorem exp_deriv (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
    (x : ℝ) : HasDerivAt e (e x) x := by
  have h1 := (hasDerivAt_shift (exp_deriv_zero e hadd hlow) x).const_mul (e x)
  have h2 : (fun y => e x * e (y - x)) = e := funext fun y => by rw [← hadd, add_sub_cancel]
  rw [h2, mul_one] at h1
  exact h1

theorem eq_exp (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
    (x : ℝ) : e x = Real.exp x := by
  have h1 : ∀ y, HasDerivAt (fun y => e y * Real.exp (-y)) 0 y := fun y => by
    have h := (exp_deriv e hadd hlow y).fun_mul (hasDerivAt_neg y).exp
    have h0 : e y * Real.exp (-y) + e y * (Real.exp (-y) * -1) = 0 := by ring
    rw [h0] at h
    exact h
  have h2 : e x * Real.exp (-x) = e 0 * Real.exp (-0) := const_of_hasDerivAt h1 x
  rw [exp_zero' e hadd hlow, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at h2
  exact (mul_inv_eq_one₀ (Real.exp_ne_zero x)).1 h2

/-- The laws of a cosine and a sine on the reals. -/
structure Trig (c s : ℝ → ℝ) : Prop where
  sin_add : ∀ x y, s (x + y) = s x * c y + c x * s y
  cos_add : ∀ x y, c (x + y) = c x * c y + -(s x * s y)
  pyth : ∀ x, s x * s x + c x * c x = 1
  near : ∀ x m, -m ≤ x → x ≤ m → m + m ≤ 1 → -(m * m) ≤ s x + -x ∧ s x + -x ≤ m * m

theorem Trig.near_abs {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |s x - x| ≤ x * x := by
  have h := T.near x |x| (neg_abs_le x) (le_abs_self x) (by linarith)
  rw [abs_mul_abs_self, ← sub_eq_add_neg] at h
  exact abs_le.2 h

theorem Trig.sin_zero {c s : ℝ → ℝ} (T : Trig c s) : s 0 = 0 := by
  have h := T.near_abs 0 (by rw [abs_zero]; exact one_half_pos.le)
  rw [sub_zero, mul_zero] at h
  exact abs_nonpos_iff.1 h

theorem Trig.cos_zero {c s : ℝ → ℝ} (T : Trig c s) : c 0 = 1 := by
  have h1 := T.cos_add 0 0
  have h2 := T.pyth 0
  rw [T.sin_zero, mul_zero] at h1 h2
  rw [add_zero, neg_zero, add_zero] at h1
  rw [zero_add] at h2
  exact h1.trans h2

theorem Trig.sin_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt s 1 0 := by
  refine hasDerivAt_of_sq s 1 (fun h hh => ?_)
  rw [T.sin_zero, sub_zero, mul_one]
  have h1 := T.near_abs h hh
  have h2 := mul_self_nonneg h
  linarith

theorem Trig.abs_sin_le {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |s x| ≤ |x + x| := by
  have h1 := T.near_abs x hx
  have h2 : |s x| - |x| ≤ |s x - x| := abs_sub_abs_le_abs_sub _ _
  have h3 : |x| * |x| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
  rw [abs_mul_abs_self, mul_one] at h3
  rw [← two_mul, abs_mul, abs_two]
  linarith

theorem Trig.cos_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt c 0 0 := by
  refine hasDerivAt_of_sq c 0 (fun h hh => ?_)
  have h0 : |h / 2| ≤ 1 / 2 := by
    have := abs_le.1 hh
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := abs_le_iff_mul_self_le.1 (T.abs_sin_le (h / 2) h0)
  have h2 := T.cos_add (h / 2) (h / 2)
  have h3 := T.pyth (h / 2)
  have h4 := mul_self_nonneg (s (h / 2))
  rw [add_halves] at h1 h2
  rw [T.cos_zero, mul_zero, sub_zero]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Trig.sin_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt s (c x) x := by
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (s x)).fun_add
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (c x))
  have h2 : (fun y => s x * c (y - x) + c x * s (y - x)) = s :=
    funext fun y => by rw [← T.sin_add, add_sub_cancel]
  rw [h2, mul_zero, mul_one, zero_add] at h1
  exact h1

theorem Trig.cos_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt c (-s x) x := by
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (c x)).fun_add
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (s x)).fun_neg
  have h2 : (fun y => c x * c (y - x) + -(s x * s (y - x))) = c :=
    funext fun y => by rw [← T.cos_add, add_sub_cancel]
  rw [h2, mul_zero, mul_one, zero_add] at h1
  exact h1

theorem Trig.eq_cos_sin {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) :
    c x = Real.cos x ∧ s x = Real.sin x := by
  have h1 : ∀ y, HasDerivAt (fun y => (c y - Real.cos y) * (c y - Real.cos y)
      + (s y - Real.sin y) * (s y - Real.sin y)) 0 y := fun y => by
    have hc := (T.cos_deriv y).fun_sub (Real.hasDerivAt_cos y)
    have hs := (T.sin_deriv y).fun_sub (Real.hasDerivAt_sin y)
    have h := (hc.fun_mul hc).fun_add (hs.fun_mul hs)
    have h0 : ∀ u v w z : ℝ, (-w - -z) * (u - v) + (u - v) * (-w - -z)
      + ((u - v) * (w - z) + (w - z) * (u - v)) = 0 := fun u v w z => by ring
    rw [h0] at h
    exact h
  have h2 : (c x - Real.cos x) * (c x - Real.cos x) + (s x - Real.sin x) * (s x - Real.sin x)
      = (c 0 - Real.cos 0) * (c 0 - Real.cos 0) + (s 0 - Real.sin 0) * (s 0 - Real.sin 0) :=
    const_of_hasDerivAt h1 x
  rw [T.cos_zero, T.sin_zero, Real.cos_zero, Real.sin_zero, sub_self, sub_self, mul_zero, add_zero] at h2
  have h3 := mul_self_add_mul_self_eq_zero.1 h2
  exact ⟨sub_eq_zero.1 h3.1, sub_eq_zero.1 h3.2⟩


/-! ### Over bare operations -/

/-- These are Mathlib's operations on ℝ. -/
structure Ops (zero one : ℝ) (add mul : ℝ → ℝ → ℝ) (neg : ℝ → ℝ) (lt le : ℝ → ℝ → Prop) : Prop where
  zero_eq : (0 : ℝ) = zero
  one_eq : (1 : ℝ) = one
  add_eq : (fun x y : ℝ => x + y) = add
  mul_eq : (fun x y : ℝ => x * y) = mul
  neg_eq : (fun x : ℝ => -x) = neg
  lt_eq : (fun x y : ℝ => x < y) = lt
  le_eq : (fun x y : ℝ => x ≤ y) = le

variable {zero one : ℝ} {add mul : ℝ → ℝ → ℝ} {neg : ℝ → ℝ} {lt le : ℝ → ℝ → Prop}

theorem ops (add_eq : (fun x y : ℝ => x + y) = add) (mul_eq : (fun x y : ℝ => x * y) = mul) (neg_eq : (fun x : ℝ => -x) = neg)
    (lt_eq : (fun x y : ℝ => x < y) = lt) (le_eq : (fun x y : ℝ => x ≤ y) = le)
    (add_zero : ∀ x, add x zero = x) (mul_one : ∀ x, mul x one = x) : Ops zero one add mul neg lt le := by
  subst add_eq mul_eq
  exact ⟨(add_zero 0).symm.trans (zero_add zero), (mul_one 1).symm.trans (one_mul one), rfl, rfl, neg_eq, lt_eq, le_eq⟩

theorem zero_eq (O : Ops zero one add mul neg lt le) : (0 : ℝ) = zero := O.zero_eq
theorem one_eq (O : Ops zero one add mul neg lt le) : (1 : ℝ) = one := O.one_eq

theorem sub_eq (O : Ops zero one add mul neg lt le) (x y : ℝ) : x - y = add x (neg y) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact sub_eq_add_neg x y

theorem inv_eq (O : Ops zero one add mul neg lt le) (i : ℝ → ℝ)
    (mul_inv : ∀ x, ¬ x = zero → mul x (i x) = one) (inv_zero : i zero = zero) (x : ℝ) : x⁻¹ = i x := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  by_cases h : x = 0
  · rw [h, inv_zero, _root_.inv_zero]
  · exact (eq_inv_of_mul_eq_one_right (mul_inv x h)).symm

theorem max_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x y : ℝ) : max x y = m x y := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact le_antisymm (max_le_iff.2 ((h x y _).1 le_rfl)) ((h x y _).2 (max_le_iff.1 le_rfl))

theorem min_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
    (h : ∀ x y z, le z (m x y) ↔ le z x ∧ le z y) (x y : ℝ) : min x y = m x y := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact le_antisymm ((h x y _).2 (le_min_iff.1 le_rfl)) (le_min_iff.2 ((h x y _).1 le_rfl))

theorem abs_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x : ℝ) : |x| = m x (neg x) := by
  have e := max_eq O m h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact abs_eq_max_neg.trans (e x (-x))

theorem natCast_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (h0 : w Nat.zero = zero)
    (hs : ∀ n, w (Nat.succ n) = add (w n) one) (n : ℕ) : (n : ℝ) = w n := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  induction n with
  | zero => exact Nat.cast_zero.trans h0.symm
  | succ n ih => exact (Nat.cast_succ n).trans ((congrArg (· + 1) ih).trans (hs n).symm)

theorem intCast_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (hw : ∀ n : ℕ, (n : ℝ) = w n) (z : ℤ) :
    (z : ℝ) = add (w z.toNat) (neg (w (-z).toNat)) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  show (z : ℝ) = w z.toNat + -w (-z).toNat
  rw [← hw, ← hw, ← sub_eq_add_neg, ← Int.cast_natCast z.toNat, ← Int.cast_natCast (-z).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]

theorem ratCast_eq (O : Ops zero one add mul neg lt le) (r : ℚ → ℝ) (o : ℚ) (ho : ∀ q, q * o = q) (h1 : r o = one)
    (ha : ∀ p q, r (p + q) = add (r p) (r q)) (hm : ∀ p q, r (p * q) = mul (r p) (r q)) (q : ℚ) : (q : ℝ) = r q := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain rfl : o = 1 := (one_mul o).symm.trans (ho 1)
  exact (eq_ratCast (RingHom.mk' ⟨⟨r, h1⟩, hm⟩ ha) q).symm

theorem pow_eq (O : Ops zero one add mul neg lt le) (p : ℝ → ℕ → ℝ) (h0 : ∀ x, p x Nat.zero = one)
    (hs : ∀ x n, p x (Nat.succ n) = mul x (p x n)) (x : ℝ) (n : ℕ) : x ^ n = p x n := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  induction n with
  | zero => exact (pow_zero x).trans (h0 x).symm
