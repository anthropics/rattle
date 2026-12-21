-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs

/-! The mode of a processor, and other facts read from its registers. -/

@[expose] public section
namespace X86

/-! ## Modes -/

/-- `compat16` and `compat32` are in long mode. `wideV86` is 32-bit code in virtual-8086 mode. -/
inductive Mode
  | real16 | real32 | v86 | wideV86 | protected16 | protected32 | compat16 | compat32 | long64
  deriving DecidableEq

def Mode.is64Bit (m : Mode) : Bool := m == .long64

def Mode.codeSize : Mode → Size16Up
  | .long64 => .b64
  | .real32 | .wideV86 | .protected32 | .compat32 => .b32
  | .real16 | .v86 | .protected16 | .compat16 => .b16

/-- How many of the first 16 vector registers the mode can name. -/
def Mode.lowVectors (m : Mode) : Nat := if m.is64Bit then 16 else 8

def Mode.hasVex : Mode → Bool
  | .real16 | .real32 | .v86 | .wideV86 => false
  | _ => true

/-- Outside long mode the 64-bit flag is ignored, so the 32-bit flag alone gives the size. -/
def CodeSize.mode (longModeActive : Bool) : CodeSize → Mode
  | .code16 => if longModeActive then .compat16 else .protected16
  | .code32 => if longModeActive then .compat32 else .protected32
  | .code64 => if longModeActive then .long64 else .protected16
  | .reserved => if longModeActive then .long64 else .protected32

/-- Real mode ignores the 64-bit flag. -/
def CodeSize.realMode : CodeSize → Mode
  | .code16 | .code64 => .real16
  | .code32 | .reserved => .real32

/-- Only VMRUN starts 32-bit code in virtual-8086 mode. APM 2 15.5.1. -/
def CodeSize.v86Mode : CodeSize → Mode
  | .code16 | .code64 => .v86
  | .code32 | .reserved => .wideV86

def Regs.mode (r : Regs) : Mode :=
  if !r.cr0.pe then r.cs.codeSize.realMode
  else if r.systemFlags.vm && !r.efer.lma then r.cs.codeSize.v86Mode
  else r.cs.codeSize.mode r.efer.lma

/-- The bits that select the mode agree, as they do when a processor starts an instruction. An
SVM guest may page in real mode (APM 2 15.19). -/
def Regs.consistent (r : Regs) : Bool :=
  r.efer.lma == (r.efer.lme && r.cr0.pg) &&
    (if r.efer.lma then r.cr4.pae else !r.cr4.pcide) &&
    (r.cr0.pe || ((!r.cr0.pg || r.virt.inSvmGuest) && r.cpl == ring0)) &&
    (!r.systemFlags.vm || (!r.efer.lma && r.cpl == ring3))

def Regs.in64BitMode (r : Regs) : Bool := r.mode.is64Bit

def Regs.inRealMode (r : Regs) : Bool := !r.cr0.pe

def Regs.inV86Mode (r : Regs) : Bool := r.mode == .v86 || r.mode == .wideV86

/-- The two modes in which selectors are addresses. -/
def Regs.in8086Mode (r : Regs) : Bool := r.inRealMode || r.inV86Mode

/-! ## Privilege -/

def Regs.inUserMode (r : Regs) : Bool := r.cpl == ring3

def Regs.ioPrivileged (r : Regs) : Bool := Bits.ule r.cpl r.systemFlags.iopl

/-- Whether the program is kept from the real interrupt flag. -/
def Regs.ioplSensitive (r : Regs) : Bool := r.inV86Mode && !r.ioPrivileged

/-- Whether VIF can stand in for IF. SDM 3B 23.3.2 and 23.4, APM 2 8.10. -/
def Regs.virtualInterrupts (r : Regs) : Bool :=
  if r.inV86Mode then r.cr4.vme else r.cr4.pvi && r.inUserMode
