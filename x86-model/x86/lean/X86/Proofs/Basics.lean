-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Table

/-! Facts about tables. -/

@[expose] public section
namespace X86.Table
variable {κ α : Type} [DecidableEq κ] [Hashable κ] (t : Table κ α) (k j : κ) (a b : α)

