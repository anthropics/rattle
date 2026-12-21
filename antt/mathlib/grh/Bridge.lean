-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Mathlib
open Filter Topology Finset

/-! From the Riemann Hypothesis and its generalization to Dirichlet L-functions, in Mathlib's terms,
to statements about partial sums of Dirichlet series, in any complete ordered field. -/

namespace Bridge

/-- The hypothesis for Dirichlet L-functions in Mathlib's terms: a zero in the critical strip lies on the line. -/
def MathlibGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (z : ℂ),
    ψ.LFunction z = 0 → 0 < z.re ∧ z.re < 1 → z.re = 1 / 2

section Series


/-- A sum over the first N naturals is the sum over all residues. -/
theorem series_sum_range {N : ℕ} [NeZero N] (Ψ : ZMod N → ℂ) :
    ∑ k ∈ range N, Ψ (k : ZMod N) = ∑ j, Ψ j :=
  sum_nbij' (fun k : ℕ => (k : ZMod N)) (fun j : ZMod N => j.val)
    (fun _ _ => mem_univ _) (fun j _ => mem_range.mpr (ZMod.val_lt j))
    (fun _ hk => ZMod.val_natCast_of_lt (mem_range.mp hk))
    (fun j _ => ZMod.natCast_zmod_val j) (fun _ _ => rfl)

theorem series_period_zero {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j = 0) :
    ∑ k ∈ range N, Φ ((k + 1 : ℕ) : ZMod N) = 0 := by
  have h1 : ∑ k ∈ range N, Φ ((k + 1 : ℕ) : ZMod N) = ∑ k ∈ range N, Φ ((k : ZMod N) + 1) :=
    sum_congr rfl fun k _ => congrArg Φ (Nat.cast_succ k)
  have h2 : ∑ k ∈ range N, Φ ((k : ZMod N) + 1) = ∑ j : ZMod N, Φ (j + 1) :=
    series_sum_range fun j => Φ (j + 1)
  have h3 : ∑ j : ZMod N, Φ (j + 1) = ∑ j, Φ j := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) Φ
  exact h1.trans (h2.trans (h3.trans hΦ))

theorem series_periodic {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j = 0) (n : ℕ) :
    ∑ k ∈ range (n + N), Φ ((k + 1 : ℕ) : ZMod N) = ∑ k ∈ range n, Φ ((k + 1 : ℕ) : ZMod N) := by
  induction n with
  | zero => rw [Nat.zero_add, series_period_zero Φ hΦ, sum_range_zero]
  | succ n ih =>
    have h : ((n + N + 1 : ℕ) : ZMod N) = ((n + 1 : ℕ) : ZMod N) := by
      rw [Nat.add_right_comm n N 1, Nat.cast_add (n + 1) N, ZMod.natCast_self, add_zero]
    rw [Nat.add_right_comm n 1 N, sum_range_succ, sum_range_succ, ih, h]

/-- A periodic sequence is bounded. -/
theorem series_bound_of_periodic {N : ℕ} (hN : 0 < N) (g : ℕ → ℂ) (hg : ∀ n, g (n + N) = g n) (n : ℕ) :
    ‖g n‖ ≤ ∑ k ∈ range N, ‖g k‖ := by
  have h : g (n % N) = g n := Function.Periodic.map_mod_nat hg n
  rw [← h]
  exact single_le_sum (f := fun k => ‖g k‖) (fun k _ => norm_nonneg (g k))
    (mem_range.mpr (Nat.mod_lt n hN))

/-- Summation by parts. -/
theorem series_by_parts (a e : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ range M, a k * e k =
      ∑ k ∈ range M, (∑ i ∈ range (k + 1), a i) * (e k - e (k + 1)) + (∑ i ∈ range M, a i) * e M := by
  induction M with
  | zero => rw [sum_range_zero, sum_range_zero, sum_range_zero, zero_mul, add_zero]
  | succ M ih =>
    rw [sum_range_succ (fun k => a k * e k), ih,
      sum_range_succ (fun k => (∑ i ∈ range (k + 1), a i) * (e k - e (k + 1))), sum_range_succ a M]
    ring

theorem series_deriv_bound {s : ℂ} (hs : 0 < s.re) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx), Complex.sub_re,
    Complex.neg_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx (by linarith)) (norm_nonneg s)

theorem series_step_real {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖((a + 1 : ℝ) : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y : ℝ => (y : ℂ) ^ (-s))
    (f' := fun y : ℝ => -s * (y : ℂ) ^ (-s - 1)) (a := a) (b := a + 1) (C := ‖s‖ * a ^ (-s.re - 1))
    (fun x hx => (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hs0).hasDerivWithinAt)
    (fun x hx => series_deriv_bound hs ha hx.1) (a + 1)
    (Set.right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one))
  rw [add_sub_cancel_left, mul_one] at h
  exact h

/-- The difference of two consecutive powers. -/
theorem series_step {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 1 + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  have h := series_step_real hs (a := ((n + 1 : ℕ) : ℝ)) (Nat.cast_pos.mpr (Nat.succ_pos n))
  rw [← Nat.cast_succ (n + 1), Complex.ofReal_natCast, Complex.ofReal_natCast] at h
  rw [norm_sub_rev]
  exact h

/-- The terms of the series after summation by parts. -/
noncomputable def series_term (a : ℕ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  (∑ i ∈ range (n + 1), a i) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 1 + 1 : ℕ) : ℂ) ^ (-s))

theorem series_term_bound {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {δ R : ℝ} (hδ : 0 < δ)
    (n : ℕ) {w : ℂ} (h1 : δ ≤ w.re) (h2 : ‖w‖ ≤ R) :
    ‖series_term a n w‖ ≤ C * (R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h2
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have h3 : ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn (sub_le_sub_right (neg_le_neg h1) 1)
  have h4 : ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) ≤ R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
    mul_le_mul h2 h3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR0
  rw [series_term, norm_mul]
  exact mul_le_mul (hC (n + 1)) ((series_step (hδ.trans_le h1) n).trans h4) (norm_nonneg _) hC0

theorem series_summable_bound (C R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ => C * (R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)) := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ (-δ - 1) := Real.summable_nat_rpow.mpr (by linarith)
  exact (((summable_nat_add_iff 1).mpr h).mul_left R).mul_left C

theorem series_cpow_differentiable (n : ℕ) :
    Differentiable ℂ fun w : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-w) :=
  fun _ => DifferentiableAt.const_cpow differentiableAt_id.neg
    (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))

theorem series_term_differentiable (a : ℕ → ℂ) (n : ℕ) : Differentiable ℂ (series_term a n) :=
  ((series_cpow_differentiable n).sub (series_cpow_differentiable (n + 1))).const_mul _

theorem series_tail {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun M : ℕ => (∑ i ∈ range M, a i) * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr h1
  have h3 := h2.const_mul C
  rw [mul_zero] at h3
  refine squeeze_zero_norm (fun M => ?_) h3
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M), Complex.neg_re]
  exact mul_le_mul_of_nonneg_right (hC M) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- With bounded partial sums, the Dirichlet series converges right of 0. -/
theorem series_tendsto_tsum {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {s : ℂ}
    (hs : 0 < s.re) :
    Tendsto (fun M : ℕ => ∑ k ∈ range M, a k * ((k + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (∑' n, series_term a n s)) := by
  have h1 : Summable fun n => series_term a n s :=
    Summable.of_norm_bounded (series_summable_bound C ‖s‖ hs)
      fun n => series_term_bound hC hs n le_rfl le_rfl
  have h2 := h1.hasSum.tendsto_sum_nat.add (series_tail hC hs)
  rw [add_zero] at h2
  exact h2.congr fun M => (series_by_parts a (fun k => ((k + 1 : ℕ) : ℂ) ^ (-s)) M).symm

theorem series_open (δ R : ℝ) : IsOpen ({w : ℂ | δ < w.re} ∩ Metric.ball 0 R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball

theorem series_analytic {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (R : ℝ) :
    AnalyticOnNhd ℂ (fun w : ℂ => ∑' n, series_term a n w) ({w : ℂ | δ < w.re} ∩ Metric.ball 0 R) :=
  (Complex.differentiableOn_tsum_of_summable_norm (series_summable_bound C R hδ)
    (fun n => (series_term_differentiable a n).differentiableOn) (series_open δ R)
    (fun n _ hw => series_term_bound hC hδ n (le_of_lt hw.1)
      (le_of_lt (mem_ball_zero_iff.mp hw.2)))).analyticOnNhd (series_open δ R)

/-- Right of 1 the series converges to the L-function. -/
theorem series_of_one_lt {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun M : ℕ => ∑ k ∈ range M, Φ ((k + 1 : ℕ) : ZMod N) * ((k + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (ZMod.LFunction Φ s)) := by
  have h1 : HasSum (LSeries.term (fun n : ℕ => Φ (n : ZMod N)) s)
      (LSeries (fun n : ℕ => Φ (n : ZMod N)) s) :=
    (ZMod.LSeriesSummable_of_one_lt_re Φ hs).LSeriesHasSum
  have h2 := (tendsto_add_atTop_iff_nat 1).mpr h1.tendsto_sum_nat
  rw [ZMod.LFunction_eq_LSeries Φ hs]
  refine h2.congr fun M => ?_
  rw [sum_range_succ', LSeries.term_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_neg, div_eq_mul_inv]

/-- A periodic function of mean zero: its Dirichlet series converges to its L-function right of 0. -/
theorem tendsto_LFunction {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j = 0) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun M : ℕ => ∑ k ∈ range M, Φ ((k + 1 : ℕ) : ZMod N) * ((k + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (ZMod.LFunction Φ s)) := by
  have hC := series_bound_of_periodic (NeZero.pos N)
    (fun n => ∑ k ∈ range n, Φ ((k + 1 : ℕ) : ZMod N)) (series_periodic Φ hΦ)
  have hδ : 0 < s.re / 2 := half_pos hs
  have hre : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hF := series_analytic hC hδ (‖s‖ + 3)
  have hL : AnalyticOnNhd ℂ (ZMod.LFunction Φ)
      ({w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3)) :=
    (ZMod.differentiable_LFunction_of_sum_zero hΦ).differentiableOn.analyticOnNhd (series_open _ _)
  have hU : IsPreconnected ({w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3)) :=
    ((convex_halfSpace_re_gt (s.re / 2)).inter (convex_ball 0 (‖s‖ + 3))).isPreconnected
  have hz1 : 1 < ((‖s‖ + 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hz : ((‖s‖ + 2 : ℝ) : ℂ) ∈ {w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3) := by
    refine ⟨?_, mem_ball_zero_iff.mpr ?_⟩
    · show s.re / 2 < ((‖s‖ + 2 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; linarith
    · rw [Complex.norm_of_nonneg (by linarith)]; linarith
  have hsU : s ∈ {w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3) :=
    ⟨half_lt_self hs, mem_ball_zero_iff.mpr (by linarith)⟩
  have hnear : ∀ᶠ w in 𝓝 ((‖s‖ + 2 : ℝ) : ℂ), 1 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz1
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hL hU hz
    (hnear.mono fun w hw => tendsto_nhds_unique (series_tendsto_tsum hC (zero_lt_one.trans hw))
      (series_of_one_lt Φ hw)) hsU
  rw [← heq]
  exact series_tendsto_tsum hC hs


end Series

section Real




/-! ### Shared steps -/

theorem re_point (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem im_point (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-- A power of a positive whole number, in real terms. -/
theorem cpow_split (σ t : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((Real.exp (-(σ * Real.log (k + 1))) : ℝ) : ℂ) *
        (((Real.cos (t * Real.log (k + 1)) : ℝ) : ℂ)
          + -((Real.sin (t * Real.log (k + 1)) : ℝ) : ℂ) * Complex.I) := by
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hl : Complex.log ((k + 1 : ℕ) : ℂ) = ((Real.log (k + 1) : ℝ) : ℂ) := by
    rw [← Complex.natCast_log, Nat.cast_succ]
  have he : ((Real.log (k + 1) : ℝ) : ℂ) * (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((-(σ * Real.log (k + 1)) : ℝ) : ℂ) + (-((t * Real.log (k + 1) : ℝ) : ℂ)) * Complex.I := by
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [Complex.cpow_def_of_ne_zero hk, hl, he, Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- A complex series made of two real series that tend to zero has the limit zero. -/
theorem zero_of_parts (f : ℕ → ℂ) (A B : ℕ → ℝ) (c L : ℂ) (h : ∀ k, f k = (A k : ℂ) + (B k : ℂ) * c)
    (hf : Tendsto (fun M : ℕ => ∑ k ∈ range M, f k) atTop (𝓝 L))
    (hA : Tendsto (fun M : ℕ => ∑ k ∈ range M, A k) atTop (𝓝 0))
    (hB : Tendsto (fun M : ℕ => ∑ k ∈ range M, B k) atTop (𝓝 0)) : L = 0 := by
  have e : ∀ M : ℕ, ∑ k ∈ range M, f k =
      ((∑ k ∈ range M, A k : ℝ) : ℂ) + ((∑ k ∈ range M, B k : ℝ) : ℂ) * c := by
    intro M
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => h k
  have hA' := (Complex.continuous_ofReal.tendsto 0).comp hA
  have hB' := (Complex.continuous_ofReal.tendsto 0).comp hB
  have hL : L = ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * c :=
    tendsto_nhds_unique (hf.congr e) (hA'.add (hB'.mul_const c))
  rw [hL, Complex.ofReal_zero, zero_mul, add_zero]

theorem double_of_half {σ : ℝ} (h : σ = 1 / 2) : σ + σ = 1 := by
  rw [h, add_halves]

/-! ### The zeta function -/

theorem zmod_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have e : ((x.val : ℕ) : ZMod 2) = x := ZMod.natCast_zmod_val x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ (ZMod.val_lt x)) with h | h
  · exact Or.inl (by rw [← e, h, Nat.cast_zero])
  · exact Or.inr (by rw [← e, h, Nat.cast_one])

theorem sum_zmod_two (f : ZMod 2 → ℂ) : ∑ j, f j = f 0 + f 1 := by
  have e : ({0, 1} : Finset (ZMod 2)) = Finset.univ := Finset.eq_univ_of_forall fun x =>
    Finset.mem_insert.mpr ((zmod_two x).imp_right Finset.mem_singleton.mpr)
  rw [← e, Finset.sum_pair zero_ne_one]

/-- The signs of the alternating series. -/
noncomputable def alt (j : ZMod 2) : ℂ := (-1) ^ (j.val + 1)

theorem alt_zero : alt 0 = -1 := by
  rw [alt, ZMod.val_zero, zero_add, pow_one]

theorem alt_succ (k : ℕ) : alt ((k + 1 : ℕ) : ZMod 2) = (-1) ^ k := by
  rw [alt, ZMod.val_natCast, pow_succ, ← neg_one_pow_eq_pow_mod_two, pow_succ, mul_assoc, neg_mul_neg,
    one_mul, mul_one]

theorem alt_one : alt 1 = 1 := by
  have h := alt_succ 0
  rwa [zero_add, Nat.cast_one, pow_zero] at h

theorem sum_alt : ∑ j, alt j = 0 := by
  rw [sum_zmod_two, alt_zero, alt_one, neg_add_cancel]

/-- The L-function of the constant 1 is the zeta function. -/
theorem LFunction_const {N : ℕ} [NeZero N] {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (fun _ : ZMod N => (1 : ℂ)) s = riemannZeta s := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (lt_of_lt_of_eq Nat.one_lt_ofNat Complex.rank_real_complex.symm) _).isPreconnected
  have h2 : (1 : ℝ) < (((2 : ℝ) : ℝ) : ℂ).re := one_lt_two
  have hne : (((2 : ℝ) : ℝ) : ℂ) ∈ ({1}ᶜ : Set ℂ) := fun h =>
    h2.ne' (congrArg Complex.re (Set.mem_singleton_iff.mp h))
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction (fun _ : ZMod N => (1 : ℂ))) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun u hu => (ZMod.differentiableAt_LFunction _ u (Or.inl hu)).differentiableWithinAt)
      isOpen_compl_singleton
  have hg : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun u hu => (differentiableAt_riemannZeta hu).differentiableWithinAt) isOpen_compl_singleton
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (((2 : ℝ) : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hpc hne (Filter.mem_of_superset hV ?_) hs
  intro z hz
  exact (ZMod.LFunction_eq_LSeries _ hz).trans (LSeries_one_eq_riemannZeta hz)

theorem LFunction_alt {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction alt s = (1 - 2 * ((2 : ℕ) : ℂ) ^ (-s)) * riemannZeta s := by
  have h := LFunction_const (N := 2) hs
  rw [ZMod.LFunction, sum_zmod_two, map_zero, HurwitzZeta.hurwitzZeta_zero] at h
  rw [ZMod.LFunction, sum_zmod_two, map_zero, HurwitzZeta.hurwitzZeta_zero, alt_zero, alt_one]
  linear_combination h

theorem factor_ne_zero {s : ℂ} (hs : s.re < 1) : (1 - 2 * ((2 : ℕ) : ℂ) ^ (-s)) ≠ 0 := by
  intro h
  have h1 := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos two_pos, Complex.norm_two, Complex.neg_re,
    Nat.cast_two] at h1
  have h2 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-s.re) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hs)
  rw [Real.rpow_neg_one] at h2
  have h3 := mul_lt_mul_of_pos_left h2 (two_pos : (0 : ℝ) < 2)
  rw [mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at h3
  exact h3.ne h1

theorem not_trivial_zero {s : ℂ} (hs : 0 < s.re) : ¬∃ n : ℕ, s = -2 * (n + 1) := by
  rintro ⟨n, hn⟩
  have e : s = ((-2 * (n + 1) : ℝ) : ℂ) := by
    rw [hn, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [e, Complex.ofReal_re] at hs
  exact lt_asymm hs (mul_neg_of_neg_of_pos (neg_lt_zero.mpr two_pos) (Nat.cast_add_one_pos n))

theorem rh_real (H : RiemannHypothesis) (σ t : ℝ) (h0 : 0 < σ) (h1 : σ < 1)
    (hA : Tendsto (fun M : ℕ => ∑ k ∈ range M,
      (-1 : ℝ) ^ k * (Real.exp (-(σ * Real.log (k + 1))) * Real.cos (t * Real.log (k + 1)))) atTop (𝓝 0))
    (hB : Tendsto (fun M : ℕ => ∑ k ∈ range M,
      (-1 : ℝ) ^ k * (Real.exp (-(σ * Real.log (k + 1))) * Real.sin (t * Real.log (k + 1)))) atTop (𝓝 0)) :
    σ + σ = 1 := by
  have hr := re_point σ t
  have hs0 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := lt_of_lt_of_eq h0 hr.symm
  have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 := lt_of_eq_of_lt hr h1
  have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => hs1.ne (congrArg Complex.re h)
  have hL : ZMod.LFunction alt ((σ : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    refine zero_of_parts _ _ _ (-Complex.I) _ (fun k => ?_) (tendsto_LFunction alt sum_alt hs0) hA hB
    rw [alt_succ, cpow_split]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  rw [LFunction_alt hne] at hL
  have hz := (mul_eq_zero.mp hL).resolve_left (factor_ne_zero hs1)
  exact double_of_half (hr.symm.trans (H _ hz (not_trivial_zero hs0) hne))

/-! ### Dirichlet L-functions -/

/-- A multiplicative periodic function that vanishes off the units is a Dirichlet character. -/
theorem exists_character (N : ℕ) [NeZero N] (F : ℕ → ℂ) (F_one : F 1 = 1)
    (F_mul : ∀ m n, F (m * n) = F m * F n) (F_per : ∀ n, F (n + N) = F n)
    (F_off : ∀ n, ¬ Nat.Coprime n N → F n = 0) :
    ∃ χ : DirichletCharacter ℂ N, ∀ n : ℕ, χ (n : ZMod N) = F n := by
  have hmod : ∀ n, F (n % N) = F n := Function.Periodic.map_mod_nat F_per
  have hcast : ∀ n : ℕ, F (n : ZMod N).val = F n := fun n => by rw [ZMod.val_natCast, hmod]
  have hone : F (1 : ZMod N).val = 1 := by rw [← Nat.cast_one (R := ZMod N), hcast, F_one]
  have hmul : ∀ x y : ZMod N, F (x * y).val = F x.val * F y.val := fun x y => by
    rw [ZMod.val_mul, hmod, F_mul]
  have hoff : ∀ x : ZMod N, ¬ IsUnit x → F x.val = 0 := fun x hx =>
    F_off _ fun hc => hx (by
      have hu := (ZMod.isUnit_iff_coprime x.val N).mpr hc
      rwa [ZMod.natCast_zmod_val] at hu)
  exact ⟨⟨⟨⟨fun x => F x.val, hone⟩, hmul⟩, hoff⟩, hcast⟩

theorem mul_parts (x y z w : ℝ) :
    ((x * z - y * w : ℝ) : ℂ) + ((x * w + y * z : ℝ) : ℂ) * Complex.I =
      ((x : ℂ) + (y : ℂ) * Complex.I) * ((z : ℂ) + (w : ℂ) * Complex.I) := by
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  linear_combination (-((y : ℂ) * (w : ℂ))) * Complex.I_mul_I

theorem term_parts (x y e c s : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I) * ((e : ℂ) * ((c : ℂ) + -(s : ℂ) * Complex.I)) =
      ((e * (x * c + y * s) : ℝ) : ℂ) + ((e * (y * c - x * s) : ℝ) : ℂ) * Complex.I := by
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  linear_combination (-((e : ℂ) * (y : ℂ) * (s : ℂ))) * Complex.I_mul_I

theorem grh_real (H : MathlibGRH) (N : ℕ) (hN : N ≠ 0) (a b : ℕ → ℝ)
    (a_one : a 1 = 1) (b_one : b 1 = 0)
    (a_mul : ∀ m n, a (m * n) = a m * a n - b m * b n) (b_mul : ∀ m n, b (m * n) = a m * b n + b m * a n)
    (a_per : ∀ n, a (n + N) = a n) (b_per : ∀ n, b (n + N) = b n)
    (off : ∀ n, ¬ Nat.Coprime n N → a n = 0 ∧ b n = 0)
    (nonprincipal : ∃ n, Nat.Coprime n N ∧ ¬ (a n = 1 ∧ b n = 0))
    (σ t : ℝ) (h0 : 0 < σ) (h1 : σ < 1)
    (hA : Tendsto (fun M : ℕ => ∑ k ∈ range M, Real.exp (-(σ * Real.log (k + 1))) *
      (a (k + 1) * Real.cos (t * Real.log (k + 1)) + b (k + 1) * Real.sin (t * Real.log (k + 1)))) atTop (𝓝 0))
    (hB : Tendsto (fun M : ℕ => ∑ k ∈ range M, Real.exp (-(σ * Real.log (k + 1))) *
      (b (k + 1) * Real.cos (t * Real.log (k + 1)) - a (k + 1) * Real.sin (t * Real.log (k + 1)))) atTop (𝓝 0)) :
    σ + σ = 1 := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨χ, hχ⟩ := exists_character N (fun n => (a n : ℂ) + (b n : ℂ) * Complex.I)
    (by rw [a_one, b_one, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero])
    (fun m n => by rw [a_mul, b_mul, mul_parts])
    (fun n => by rw [a_per, b_per])
    (fun n hn => by rw [(off n hn).1, (off n hn).2, Complex.ofReal_zero, zero_mul, add_zero])
  have hne : χ ≠ 1 := by
    obtain ⟨n, hn, hn'⟩ := nonprincipal
    intro h
    have e : (a n : ℂ) + (b n : ℂ) * Complex.I = 1 := by
      have e' := hχ n
      rw [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hn)] at e'
      exact e'.symm
    exact hn' ⟨(re_point _ _).symm.trans (congrArg Complex.re e),
      (im_point _ _).symm.trans (congrArg Complex.im e)⟩
  have hr := re_point σ t
  have hs0 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := lt_of_lt_of_eq h0 hr.symm
  have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 := lt_of_eq_of_lt hr h1
  have hL : ZMod.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    refine zero_of_parts _ _ _ Complex.I _ (fun k => ?_)
      (tendsto_LFunction χ (MulChar.sum_eq_zero_of_ne_one hne) hs0) hA hB
    rw [hχ, cpow_split]
    exact term_parts _ _ _ _ _
  exact double_of_half (hr.symm.trans (H N χ _ hL ⟨hs0, hs1⟩))


end Real

section Model





universe u

/-! ### Facts about the reals alone -/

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

