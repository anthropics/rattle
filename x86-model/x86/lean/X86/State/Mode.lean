















































    (!r.cr4.fred || r.inUserMode || d.codeSize == .code64)
    (!r.systemFlags.vm || (!r.efer.lma && r.cpl == ring3))
    (if r.efer.lma then r.cr4.pae else !r.cr4.pcide) &&
    (r.cr0.pe || ((!r.cr0.pg || r.virt.inSvmGuest) && r.cpl == ring0)) &&
    inGuest := r.virt.inGuest, guest := r.virt.space }
    pat := r.pat, pkru := r.pkru, pkrs := r.pkrs
    || r.busLockDue
  (off || (!r.virt.inGuest && r.cpl != ring0)) && !r.mutesBreakpoints
  d.isCode && !(r.efer.lma && d.codeSize == .reserved) &&
  deriving DecidableEq
  else if r.cr3.lamU57 then 57 else if r.cr3.lamU48 then 48 else 63
  else if r.systemFlags.vm && !r.efer.lma then r.cs.codeSize.v86Mode
  else r.cs.codeSize.mode r.efer.lma
  if !r.cr0.pe then r.cs.codeSize.realMode
  if la.msb then (if r.cr4.lamSup then r.cr4.linearBits else 63)
  if r.inV86Mode then r.cr4.vme else r.cr4.pvi && r.inUserMode
  let e := { r.cetControl with tracker := t }
  let f := { r.systemFlags with vm := false, rf := false }
  let off := r.virt.isBare && r.virt.gif && !r.cr4.vmxe && !r.efer.svme
  r.breakpointDue.hits &&& r.debug.dr7.enabled != 0#4 || r.breakpointDue == .unnamed
  r.cr4.cet && (r.cet.user.shStkEn || r.cet.user.endbrEn)
  r.cr4.lamSup || r.cr3.lamU57 || r.cr3.lamU48 || r.efer.uaie
  r.efer.lma == (r.efer.lme && r.cr0.pg) &&
  r.flags.toBits ||| (if r.ioplSensitive then { f with ie := f.vif, iopl := ring3 } else f).toBits
  { cr0 := r.cr0, cr3 := r.cr3, cr4 := r.cr4, efer := r.efer
  { r with cet := if r.inUserMode then { r.cet with user := e } else { r.cet with kernel := e } }
  | .code16 => if longModeActive then .compat16 else .protected16
  | .code16 | .code64 => .real16
  | .code16 | .code64 => .v86
  | .code32 => if longModeActive then .compat32 else .protected32
  | .code32 | .reserved => .real32
  | .code32 | .reserved => .wideV86
  | .code64 => if longModeActive then .long64 else .protected16
  | .long64 => .b64
  | .real16 | .real32 | .v86 | .wideV86 => false
  | .real16 | .v86 | .protected16 | .compat16 => .b16
  | .real32 | .wideV86 | .protected32 | .compat32 => .b32
  | .reserved => if longModeActive then .long64 else .protected32
  | _ => true
  | real16 | real32 | v86 | wideV86 | protected16 | protected32 | compat16 | compat32 | long64
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Addresses -/
/-! ## Control-flow enforcement -/
/-! ## Debug traps -/
/-! ## Hosts and guests -/
/-! ## Modes -/
/-! ## Privilege -/
/-! The mode of a processor, and other facts read from its registers. -/
/-- `compat16` and `compat32` are in long mode. `wideV86` is 32-bit code in virtual-8086 mode. -/
/-- A code segment of a size that can run: not `reserved` in long mode, and 64-bit for the kernel
/-- A debug trap is due, or perhaps due. -/
/-- A debug trap is surely due, so interrupts wait. -/
/-- Breakpoints are enabled, but GIF turns them off. APM 2 15.17. -/
/-- How many of the first 16 vector registers the mode can name. -/
/-- Not a guest, nor kernel code that has turned on virtual machines, and breakpoints act as
/-- Only VMRUN starts 32-bit code in virtual-8086 mode. APM 2 15.5.1. -/
/-- Outside 64-bit mode the shadow stack must lie below 4 GB. -/
/-- Outside long mode the 64-bit flag is ignored, so the 32-bit flag alone gives the size. -/
/-- Real mode ignores the 64-bit flag. -/
/-- TF asks for a trap after every instruction, not only after branches. -/
/-- The bits that select the mode agree, as they do when a processor starts an instruction. An
/-- The flags as PUSHF shows them. -/
/-- The lowest bit of the tag in a data address. A tag ends at bit 62, so 63 means there is none.
/-- The two modes in which selectors are addresses. -/
/-- The width of linear addresses and of the registers that hold them. -/
/-- The width of the addresses of system tables. -/
/-- Virtual-8086 mode cannot be entered while this holds. -/
/-- Whether the program is kept from the real interrupt flag. -/
/-- Whether VIF can stand in for IF. SDM 3B 23.3.2 and 23.4, APM 2 8.10. -/
@[expose] public section
abbrev Regs.paging (r : Regs) : Paging :=
def CodeSize.mode (longModeActive : Bool) : CodeSize → Mode
def CodeSize.realMode : CodeSize → Mode
def CodeSize.v86Mode : CodeSize → Mode
def Mode.codeSize : Mode → Size16Up
def Mode.hasVex : Mode → Bool
def Mode.is64Bit (m : Mode) : Bool := m == .long64
def Mode.lowVectors (m : Mode) : Nat := if m.is64Bit then 16 else 8
def Regs.addressWidth (r : Regs) : Size32Up := if r.in64BitMode then .b64 else .b32
def Regs.awaitsEndbranch (r : Regs) : Bool := r.tracking && r.cetControl.tracker == .waiting
def Regs.cetControl (r : Regs) : CetControl := if r.inUserMode then r.cet.user else r.cet.kernel
def Regs.consistent (r : Regs) : Bool :=
def Regs.ignoresTags (r : Regs) : Bool :=
def Regs.in64BitMode (r : Regs) : Bool := r.mode.is64Bit
def Regs.in8086Mode (r : Regs) : Bool := r.inRealMode || r.inV86Mode
def Regs.inRealMode (r : Regs) : Bool := !r.cr0.pe
def Regs.inUserMode (r : Regs) : Bool := r.cpl == ring3
def Regs.inV86Mode (r : Regs) : Bool := r.mode == .v86 || r.mode == .wideV86
def Regs.ioplSensitive (r : Regs) : Bool := r.inV86Mode && !r.ioPrivileged
def Regs.ioPrivileged (r : Regs) : Bool := Bits.ule r.cpl r.systemFlags.iopl
def Regs.mode (r : Regs) : Mode :=
def Regs.mutesBreakpoints (r : Regs) : Bool := !r.virt.gif && r.debug.dr7.enables != 0#8
def Regs.pushfImage (r : Regs) : Bits 64 :=
def Regs.runsPlainly (r : Regs) : Bool :=
def Regs.shadowActive (r : Regs) : Bool := r.shadowEnabled && !r.in8086Mode
def Regs.shadowEnabled (r : Regs) : Bool := r.cr4.cet && r.cetControl.shStkEn
def Regs.sspTooHigh (r : Regs) : Bool := r.shadowActive && r.addressWidth.wrap r.ssp != r.ssp
def Regs.stepsInstructions (r : Regs) : Bool := r.systemFlags.tf && !r.debug.debugCtl.btf
def Regs.systemWidth (r : Regs) : Size32Up := if r.efer.lma then .b64 else .b32
def Regs.tagStart (r : Regs) (la : Bits 64) : Nat :=
def Regs.tracking (r : Regs) : Bool := r.cr4.cet && r.cetControl.endbrEn && !r.in8086Mode
def Regs.trapDue (r : Regs) : Bool :=
def Regs.trapPending (r : Regs) : Bool := r.breakpointDue != .no || r.busLockDue
def Regs.userCetEnabled (r : Regs) : Bool :=
def Regs.virtualInterrupts (r : Regs) : Bool :=
def Regs.withTracker (r : Regs) (t : Tracker) : Regs :=
def Segment.runnable (d : Segment) (r : Regs) : Bool :=
end X86
inductive Mode
module
namespace X86
public import X86.State.Regs
SDM 3A 4.4. -/
SVM guest may page in real mode (APM 2 15.19). -/
usual. -/
with FRED. SDM 3A 8.5.2. -/
