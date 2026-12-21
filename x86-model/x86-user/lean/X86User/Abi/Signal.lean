-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! Signals, their causes, and the flags of handlers, with the kernel's values. -/

@[expose] public section

abbrev X86.User.Signo := Nat

namespace X86.User.Linux

abbrev SIGQUIT : Signo := 3
abbrev SIGILL : Signo := 4
abbrev SIGTRAP : Signo := 5
abbrev SIGABRT : Signo := 6
abbrev SIGBUS : Signo := 7
abbrev SIGFPE : Signo := 8
abbrev SIGKILL : Signo := 9
abbrev SIGSEGV : Signo := 11
abbrev SIGPIPE : Signo := 13
abbrev SIGCHLD : Signo := 17
abbrev SIGCONT : Signo := 18
abbrev SIGSTOP : Signo := 19
abbrev SIGTSTP : Signo := 20
abbrev SIGTTIN : Signo := 21
abbrev SIGTTOU : Signo := 22
abbrev SIGURG : Signo := 23
abbrev SIGXCPU : Signo := 24
abbrev SIGXFSZ : Signo := 25
abbrev SIGWINCH : Signo := 28
abbrev SIGSYS : Signo := 31
abbrev SIGRTMIN : Signo := 32
abbrev SIGRTMAX : Signo := 64

abbrev validSigno (signo : Signo) : Bool := 0 <ᵇ signo && signo ≤ᵇ SIGRTMAX

abbrev SI_USER : Bits 32 := 0#32
abbrev SI_QUEUE : Bits 32 := -1#32
abbrev SI_TIMER : Bits 32 := -2#32
abbrev SI_MESGQ : Bits 32 := -3#32
abbrev SI_ASYNCIO : Bits 32 := -4#32
abbrev SI_SIGIO : Bits 32 := -5#32
abbrev SI_TKILL : Bits 32 := -6#32
abbrev SI_DETHREAD : Bits 32 := -7#32
