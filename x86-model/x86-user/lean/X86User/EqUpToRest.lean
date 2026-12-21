-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Closed

/-! States that differ only in what is left of the instructions under way. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type}

