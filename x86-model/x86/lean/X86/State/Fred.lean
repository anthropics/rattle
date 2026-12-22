










    Bits.ofBool 1 c.skipsSlot ++ 0#1 ++ c.level
    interruptLevel := x.slice 9 2, handlerPage := x.slice 12 52 }
  (ssp1 ssp2 ssp3 : Bits 64)
  /-- A delivery that stays on the current stack skips one shadow-stack slot. -/
  /-- A stack level for each of the first 32 vectors. -/
  /-- For external interrupts of kernel code. -/
  /-- For stack levels 1 to 3. Level 0 uses the one saved for privilege level 0. -/
  /-- It also skips this many 64-byte lines of the stack. -/
  /-- The stack in use. -/
  c.handlerPage ++ 0#1 ++ c.interruptLevel ++ c.skippedLines ++ 0#2 ++
  config : FredConfig
  handlerPage : Bits 52
  interruptLevel : StackLevel
  level : StackLevel
  rsp : Table StackLevel (Bits 64)
  skippedLines : Bits 3
  skipsSlot : Bool
  stklvls : Bits 64
  { f with config.level := level }
  { level := x.slice 0 2, skipsSlot := x.bit 3, skippedLines := x.slice 6 3
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Flexible return and event delivery (FRED) enters a 64-bit kernel without the interrupt
8.2. -/
@[expose] public section
abbrev StackLevel := Bits 2
def Fred.atLevel (f : Fred) (level : StackLevel) : Fred :=
def Fred.initial : Fred := ⟨.ofBits 0#64, 0#64, .const 0#64, 0#64, 0#64, 0#64⟩
def FredConfig.ofBits (x : Bits 64) : FredConfig :=
def FredConfig.toBits (c : FredConfig) : Bits 64 :=
descriptor table. The kernel has four stack levels and sets the least level for each event. SDM 3A
end X86
module
namespace X86
public import X86.Base.Bits
public import X86.Base.Table
structure Fred where
structure FredConfig where
