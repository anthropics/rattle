
-- Copyright 2026 Anthropic PBC
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
-- SPDX-License-Identifier: Apache-2.0
/-! min and max on ℕ and ℤ as definitions, so that they stay shut and tactics read them. -/
@[reducible] def TrOv.instMinNat : Min Nat := ⟨Nat.lesser⟩
@[reducible] def TrOv.Int.instMax : Max Int := ⟨_root_.Int.greater⟩
@[reducible] def TrOv.Int.instMin : Min Int := ⟨_root_.Int.lesser⟩
@[reducible] def TrOv.Nat.instMax : Max Nat := ⟨_root_.Nat.greater⟩
import Init.Data.Int.Basic
prelude
protected def Int.greater (a b : Int) : Int := if a ≤ b then b else a
protected def Int.lesser (a b : Int) : Int := if a ≤ b then a else b
protected def Nat.greater (a b : Nat) : Nat := if a ≤ b then b else a
protected def Nat.lesser (a b : Nat) : Nat := if a ≤ b then a else b
