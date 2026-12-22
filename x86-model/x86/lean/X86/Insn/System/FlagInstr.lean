









      (whenQuirk .refusedPopfReads (void (stackWord size.size 0)))
    beforeFault (checkFlagAccess size.size)
    checkFlagAccess size.size
    clearResumeFlag
    else pure false
    gpIf (!r.virtualInterrupts)
    ie := if r.ioPrivileged then popped.ie else r.systemFlags.ie }
    let loaded := Flags.ofBits (Bits.zext 64 (← readReg (.high .ah)))
    popFlags .vifPopfKeepsTf size.size (Bits.zext 64 (← popValue size.bits))
    pushValue (Bits.zext size.bits (← regs).pushfImage)
    setFlags fun f => { loaded with of := f.of, df := f.df }
    setSystemFlags fun f => { f with ie := on }
    setVirtualFlag on
    vm := r.systemFlags.vm, iopl := guarded.iopl, vif := guarded.vif, vip := guarded.vip
    when (on && !r.systemFlags.ie) delayAfterSti
  else do
  if r.ioPrivileged then do
  let guarded := if r.cpl == ring0 then popped else r.systemFlags
  let old := (← regs).systemFlags
  let passed ← if ← showsIf .nmiAfterSti unblocked then do pure (← ask .readApic).nmiPending
  let r ← regs
  let r ← regs
  let r ← regs
  let unblocked := !r.nmiBlocked && r.virt.gif && !r.cr4.fred && !r.virt.inGuest
  restoreFlags size popped
  restoreVirtualFlag keepsTf (.ofBits popped)
  setRflags (r.rflags.splice 0 (Bits.zext size.bits popped))
  setSystemFlags (keepGuardedFlags r)
  setSystemFlags fun f => { f with vif := old.vif, vip := old.vip }
  when (!passed) (modifyRegs fun s => { s with interruptShadow := .sti })
  { popped with
  | .clc => setFlag .cf false
  | .cld => setFlags fun f => { f with df := false }
  | .cli => setInterruptFlag false
  | .cmc => setFlags fun f => { f with cf := !f.cf }
  | .lahf => do writeReg (.high .ah) (Bits.zext 8 (← regs).rflags)
  | .popf size => do
  | .pushf size => do
  | .sahf => do
  | .salc => do writeGpr .b8 .rax (-Bits.ofBool 8 (← regs).flags.cf)
  | .stc => setFlag .cf true
  | .std => setFlags fun f => { f with df := true }
  | .sti => setInterruptFlag true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Flag control. Privilege guards some of the flags. -/
/-- Load the low `size` bits of RFLAGS. -/
/-- Only privileged enough code can change these. -/
/-- POPF, and IRET in the 8086 modes, ignore the popped VIF and VIP. -/
@[expose] public section
def delayAfterSti : Sem Unit := do
def FlagInstr.run : FlagInstr → Sem Unit
def keepGuardedFlags (r : Regs) (popped : SystemFlags) : SystemFlags :=
def popFlags (keepsTf : Choice) (size : Size) (popped : Bits 64) : Sem Unit := do
def restoreFlags (size : Size) (popped : Bits 64) : Sem Unit := do
def setInterruptFlag (on : Bool) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.System.Virtual8086
public import X86.Sem.Progress
