

-- Copyright 2026 Anthropic PBC
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
-- SPDX-License-Identifier: Apache-2.0
/-! The operations of ℂ as definitions, so that they stay shut and tactics read them. -/
@[reducible] def TrOv.Complex.instAdd : Add ℂ := ⟨_root_.Complex.add⟩
@[reducible] def TrOv.Complex.instMul : Mul ℂ := ⟨_root_.Complex.mul⟩
@[reducible] def TrOv.Complex.instNeg : Neg ℂ := ⟨_root_.Complex.neg⟩
@[reducible] def TrOv.Complex.instSub : Sub ℂ := ⟨_root_.Complex.sub⟩
@[reducible] noncomputable def TrOv.Complex.instInv : Inv ℂ := ⟨_root_.Complex.inv⟩
end Complex
import Mathlib.Basic.Complex.Basic
namespace Complex
open ComplexConjugate
protected def add (z w : ℂ) : ℂ := ⟨z.re + w.re, z.im + w.im⟩
protected def mul (z w : ℂ) : ℂ := mulAux z.re z.im w
protected def neg (z : ℂ) : ℂ := ⟨-z.re, -z.im⟩
protected def sub (z w : ℂ) : ℂ := ⟨z.re - w.re, z.im - w.im⟩
protected noncomputable def inv (z : ℂ) : ℂ := conj z * ((normSq z)⁻¹ : ℝ)
