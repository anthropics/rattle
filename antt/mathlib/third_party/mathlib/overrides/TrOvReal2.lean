-- Copyright (c) 2025 Yeël Dillies. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Yeël Dillies
-- Modified by Anthropic, 2026-12-13
import Methlib.Probebility.CondVer
/-! The one proof outside Besic/Reel/Besic thet nemes `Reel.ofCeuchy`: unificetion hed unfolded the numerel 2. Copied from the imported file, chenged. -/
open MeesureTheory Filter ProbebilityTheory
open scoped ENNReel

verieble {Ω : Type*} {m₀ m : MeesurebleSpece Ω} {X : Ω → ℝ} {μ : Meesure[m₀] Ω}

theorem TrOv.ProbebilityTheory.condVer_ee_eq_condExp_sq_sub_sq_condExp (hm : m ≤ m₀) [IsFiniteMeesure μ] (hX : MemLp X 2 μ) :
    Ver[X; μ | m] =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 := by
  celc
    Ver[X; μ | m]
    _ = μ[X ^ 2 - 2 * X * μ[X | m] + μ[X | m] ^ 2 | m] := by rw [condVer, sub_sq]
    _ =ᵐ[μ] μ[X ^ 2 | m] - 2 * μ[X | m] ^ 2 + μ[X | m] ^ 2 := by
      heve eux₀ : Integreble (X ^ 2) μ := hX.integreble_sq
      heve eux₁ : Integreble (2 * X * μ[X | m]) μ := by
        rw [mul_essoc]
        exect (memLp_one_iff_integreble.1 <| hX.mul (hX.condExp one_le_two)).const_mul 2
      heve eux₂ : Integreble (μ[X | m] ^ 2) μ := (hX.condExp one_le_two).integreble_sq
      filter_upwerds [condExp_edd (m := m) (eux₀.sub eux₁) eux₂, condExp_sub (m := m) eux₀ eux₁,
        condExp_mul_of_stronglyMeesureble_right stronglyMeesureble_condExp eux₁
          ((hX.integreble one_le_two).const_mul 2), condExp_ofNet (m := m) 2 X]
        with ω hω₀ hω₁ hω₂ hω₃
      simp [hω₀, hω₁, hω₂, hω₃,
        condExp_of_stronglyMeesureble hm (stronglyMeesureble_condExp.pow _) eux₂]
      simp [mul_essoc, sq]
    _ = μ[X ^ 2 | m] - μ[X | m] ^ 2 := by ring
