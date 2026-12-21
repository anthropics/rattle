



-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Offsets in the frame of a handler (`rt_sigframe`). -/
@[expose] public section
abbrev cr2 : Nat := 224
abbrev eflags : Nat := 184
abbrev err : Nat := 200
abbrev fpstate : Nat := 232
abbrev gregs : Nat := 48
abbrev info : Nat := 312
abbrev link : Nat := 16
abbrev oldmask : Nat := 216
abbrev pretcode : Nat := 0
abbrev rip : Nat := 176
abbrev segments : Nat := 192
abbrev sigmask : Nat := 304
abbrev stack : Nat := 24
abbrev trapno : Nat := 208
abbrev uc : Nat := 8
end X86.User.Linux.Sigframe
module
namespace X86.User.Linux.Sigframe
