-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Apic
public import X86.State.Regs

/-! Events that arrive between instructions, and where they can go. -/

@[expose] public section
namespace X86

inductive Arrival
  | init | sipi | nmi | interrupt | user
  /-- A virtual NMI, or the exit for its window. It wakes a processor as an NMI does. -/
  | virtualNmi
  /-- Anything else that guest mode owes before the next instruction, such as a virtual interrupt,
  an exit or a trap. It wakes a processor as an interrupt does. -/
  | owed
  /-- Intel's preemption timer has run out. -/
  | preemption
