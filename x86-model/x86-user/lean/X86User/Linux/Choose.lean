




  request (I := interface) (.choose c)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The choices of Linux, for a kernel with any state. -/
@[expose] public section
def choose {κ : Type} (c : KernelChoice) : KernelProg interface κ c.Ans :=
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.Interface
public import X86User.Machine.KernelOps
