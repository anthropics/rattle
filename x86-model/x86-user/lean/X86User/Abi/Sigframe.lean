-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Offsets in the frame of a handler (`rt_sigframe`). -/

@[expose] public section
namespace X86.User.Linux.Sigframe

abbrev pretcode : Nat := 0
abbrev uc : Nat := 8
abbrev link : Nat := 16
abbrev stack : Nat := 24
