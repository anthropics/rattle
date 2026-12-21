-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Host
public import X86User.Linux.Kernel
public import X86User.Machine.Properties

/-! What it means for a file to be correct under Linux. docs/CLAIM.md states the claim about real
systems. -/

@[expose] public section
namespace X86.User.Linux
variable {ω : Type}

