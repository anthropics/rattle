-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Properties

/-! What the program logic proves of a process, and what it needs of the world. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (s : Closed I κ ω)
