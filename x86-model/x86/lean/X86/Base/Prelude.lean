-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Boolean comparisons, for use in definitions. -/

@[expose] public section
namespace X86

/-- A decidable order, as tests that return `Bool`. -/
class Compare (α : Type) where
  lt : α → α → Bool
  le : α → α → Bool
