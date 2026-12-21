-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bare
public import X86User.Machine.UserConfig

/-! User code outside guests runs the plain instruction cycle. -/

@[expose] public section
