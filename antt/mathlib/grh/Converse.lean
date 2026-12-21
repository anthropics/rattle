-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Bridge
open Filter Topology Finset

/-! A control: the statements of src/Riemann.antt, written over Mathlib's reals, give back the hypotheses in Mathlib's terms. -/

namespace Conv
open Bridge

noncomputable def size (σ : ℝ) (k : ℕ) : ℝ := Real.exp (-σ * Real.log (k + 1))
noncomputable def angle (t : ℝ) (k : ℕ) : ℝ := t * Real.log (k + 1)

def SeriesRH : Prop := ∀ σ t : ℝ, 0 < σ → σ < 1 →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, (-1 : ℝ) ^ k * (size σ k * Real.cos (angle t k))) atTop (𝓝 0) →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, (-1 : ℝ) ^ k * (size σ k * Real.sin (angle t k))) atTop (𝓝 0) →
  σ = 1 / 2

def Cop (m n : ℕ) : Prop := ∀ d : ℕ, d ∣ m → d ∣ n → d = 1

structure DC (N : ℕ) where
  re : ℕ → ℝ
  im : ℕ → ℝ
  one : re 1 = 1 ∧ im 1 = 0
  re_mul : ∀ m n, re (m * n) = re m * re n - im m * im n
  im_mul : ∀ m n, im (m * n) = re m * im n + im m * re n
  periodic : ∀ n, re (n + N) = re n ∧ im (n + N) = im n
  off_units : ∀ n, ¬ Cop n N → re n = 0 ∧ im n = 0

def NonPrincipal {N : ℕ} (χ : DC N) : Prop := ∃ n, Cop n N ∧ ¬ (χ.re n = 1 ∧ χ.im n = 0)

def SeriesGRH : Prop := SeriesRH ∧ ∀ N : ℕ, 0 < N → ∀ χ : DC N, NonPrincipal χ → ∀ σ t : ℝ, 0 < σ → σ < 1 →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, size σ k *
    (χ.re (k + 1) * Real.cos (angle t k) + χ.im (k + 1) * Real.sin (angle t k))) atTop (𝓝 0) →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, size σ k *
    (χ.im (k + 1) * Real.cos (angle t k) - χ.re (k + 1) * Real.sin (angle t k))) atTop (𝓝 0) →
  σ = 1 / 2

theorem parts (f : ℕ → ℂ) (A B : ℕ → ℝ) (h : ∀ k, f k = (A k : ℂ) + (B k : ℂ) * Complex.I)
    (hf : Tendsto (fun M : ℕ => ∑ k ∈ range M, f k) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => ∑ k ∈ range M, A k) atTop (𝓝 0) ∧
      Tendsto (fun M : ℕ => ∑ k ∈ range M, B k) atTop (𝓝 0) := by
  constructor
  · have h1 := (Complex.continuous_re.tendsto 0).comp hf
    rw [Complex.zero_re] at h1
    refine h1.congr fun M => ?_
    simp only [Function.comp, Complex.re_sum, h, re_point]
  · have h1 := (Complex.continuous_im.tendsto 0).comp hf
    rw [Complex.zero_im] at h1
    refine h1.congr fun M => ?_
    simp only [Function.comp, Complex.im_sum, h, im_point]

theorem split (σ t : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((size σ k : ℝ) : ℂ) * (((Real.cos (angle t k) : ℝ) : ℂ) + -((Real.sin (angle t k) : ℝ) : ℂ) * Complex.I) := by
  rw [cpow_split, size, angle, neg_mul σ]

theorem zeta_strip (H : SeriesRH) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  have hne : s ≠ 1 := fun h => h1.ne (congrArg Complex.re h)
  have hT := tendsto_LFunction alt sum_alt h0
  rw [LFunction_alt hne, hz, mul_zero] at hT
  have hs : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  have hp := parts _ (fun k => (-1 : ℝ) ^ k * (size s.re k * Real.cos (angle s.im k)))
    (fun k => -((-1 : ℝ) ^ k * (size s.re k * Real.sin (angle s.im k)))) (fun k => by
      have e := split s.re s.im k
      rw [← hs] at e
      rw [alt_succ, e]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      ring) hT
  refine H s.re s.im h0 h1 hp.1 ?_
  have h2 := hp.2.neg
  rw [neg_zero] at h2
  refine h2.congr fun M => ?_
  rw [Finset.sum_neg_distrib, neg_neg]

/-- The whole of Mathlib's form, with the regions off the strip. -/
theorem rh_conv (H : SeriesRH) : RiemannHypothesis := by
  intro s hz hnt hne
  by_cases h1 : 1 ≤ s.re
  · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h1)
  by_cases h0 : 0 < s.re
  · exact zeta_strip H s h0 (not_le.mp h1) hz
  exfalso
  have h0' : s.re ≤ 0 := not_lt.mp h0
  have hw : 1 ≤ (1 - s).re := by simp; linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hw1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := fun n h => by
    have := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at this
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have fe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hz] at fe
  have hζ := riemannZeta_ne_zero_of_one_le_re hw
  have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hwn
  have hp : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
