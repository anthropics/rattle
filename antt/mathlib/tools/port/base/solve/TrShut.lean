-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

prelude
import Init.Data.Int.Basic
/-! min and max on ℕ and ℤ as definitions, so that they stay shut and tactics read them. -/
protected def Nat.lesser (a b : Nat) : Nat := if a ≤ b then a else b
