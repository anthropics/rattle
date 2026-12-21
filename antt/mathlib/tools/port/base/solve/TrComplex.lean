-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib.Basic.Complex.Basic
/-! The operations of ℂ as definitions, so that they stay shut and tactics read them. -/
open ComplexConjugate
namespace Complex
protected def add (z w : ℂ) : ℂ := ⟨z.re + w.re, z.im + w.im⟩
protected def neg (z : ℂ) : ℂ := ⟨-z.re, -z.im⟩
