

          ((hX.integrable one_le_two).const_mul 2), condExp_ofNat (m := m) 2 X]
        condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp aux₁
        condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow _) aux₂]
        exact (memLp_one_iff_integrable.1 <| hX.mul (hX.condExp one_le_two)).const_mul 2
        rw [mul_assoc]
        with ω hω₀ hω₁ hω₂ hω₃
      filter_upwards [condExp_add (m := m) (aux₀.sub aux₁) aux₂, condExp_sub (m := m) aux₀ aux₁,
      have aux₀ : Integrable (X ^ 2) μ := hX.integrable_sq
      have aux₁ : Integrable (2 * X * μ[X | m]) μ := by
      have aux₂ : Integrable (μ[X | m] ^ 2) μ := (hX.condExp one_le_two).integrable_sq
      simp [hω₀, hω₁, hω₂, hω₃,
      simp [mul_assoc, sq]
    _ = μ[X ^ 2 - 2 * X * μ[X | m] + μ[X | m] ^ 2 | m] := by rw [condVar, sub_sq]
    _ = μ[X ^ 2 | m] - μ[X | m] ^ 2 := by ring
    _ =ᵐ[μ] μ[X ^ 2 | m] - 2 * μ[X | m] ^ 2 + μ[X | m] ^ 2 := by
    Var[X; μ | m]
    Var[X; μ | m] =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 := by
  calc
-- Authors: Yaël Dillies
-- Copyright (c) 2025 Yaël Dillies. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! The one proof outside Basic/Real/Basic that names `Real.ofCauchy`: unification had unfolded the numeral 2. Copied from the imported file, changed. -/
import Mathlib.Probability.CondVar
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
theorem TrOv.ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp (hm : m ≤ m₀) [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure[m₀] Ω}
