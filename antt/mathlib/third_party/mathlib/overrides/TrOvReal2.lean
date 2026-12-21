-- Copyright (c) 2025 Yaël Dillies. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yaël Dillies
-- Modified by Anthropic, 2026-12-13
import Mathlib.Probability.CondVar
/-! The one proof outside Basic/Real/Basic that names `Real.ofCauchy`: unification had unfolded the numeral 2. Copied from the imported file, changed. -/
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure[m₀] Ω}

theorem TrOv.ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp (hm : m ≤ m₀) [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    Var[X; μ | m] =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 := by
  calc
    Var[X; μ | m]
