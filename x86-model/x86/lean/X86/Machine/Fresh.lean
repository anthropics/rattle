-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Machine

/-! A `Fresh` machine is between instructions with nothing buffered or cached. -/

@[expose] public section
namespace X86
variable {n : Nat}

structure Processor.Fresh (c : Processor) : Prop where
  notRunning : ∀ entry rest, c.status ≠ .running entry rest
  consistent : c.regs.consistent
  /-- The last XRSTOR and the line that MONITOR watches may be remembered. -/
