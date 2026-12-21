-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Flexible return and event delivery (FRED) enters a 64-bit kernel without the interrupt
descriptor table. The kernel has four stack levels and sets the least level for each event. SDM 3A
8.2. -/

@[expose] public section
namespace X86

abbrev StackLevel := Bits 2

structure FredConfig where
  /-- The stack in use. -/
  level : StackLevel
  /-- A delivery that stays on the current stack skips one shadow-stack slot. -/
  skipsSlot : Bool
  /-- It also skips this many 64-byte lines of the stack. -/
  skippedLines : Bits 3
  /-- For external interrupts of kernel code. -/
  interruptLevel : StackLevel
