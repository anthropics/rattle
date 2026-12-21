-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Machine

/-! How the timers of a processor change the machine. -/

@[expose] public section
namespace X86
variable {n : Nat} {Mem : Type}

/-- The controller after one step of a timer, and what the timer signals. -/
