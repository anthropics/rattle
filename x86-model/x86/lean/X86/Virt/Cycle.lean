










    (Sem.forM Vmcb.afterReturn [.es, .ds, .fs, .gs])
    arrive stopped x
    Delivery.afterHiddenExit
    modifyRegs fun r => { r with debug.dr7 := .ofBits 0#64 }
    persist (setDue .no)
  cycleWith runFetched subset
  followingBranches i (byGuest (·.run i) (·.run i) (onHost i))
  let mute : Sem Unit := do
  let result ← lift (m.run (← cpu) (← regs))
  let start ← startRegs
  match i with
  modifyRegs fun _ => result
  muteBreakpoints
  when (!i.isBranchTarget (← regs)) checkEndbranch
  when (start.efer.svme && start.cpl != (← regs).cpl && !i.switchedTask start (← regs))
  when (← regs).mutesBreakpoints do if (← cpu).has .hypervisor then maybe mute else mute
  when start.mutesBreakpoints (modifyRegs fun r => { r with debug := start.debug })
  | .accepted (.diverted x) stopped => started stopped do
  | .accepted e stopped => started stopped (delivering (run (.accepted e stopped)))
  | .exception e => supervised none (delivering (run (.exception e)))
  | .instruction => started none (boundary none (afresh (run .instruction)))
  | .svm op => op.exec
  | .vmx op => op.exec
  | _ => do if (← regs).virt.isBare then onSvmHost i else VmxRoot.dispatch i
  | none => lift (.exit .resume)
  | some i => i.runWithTrapsAs start (run i)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The instruction cycle of guests and their hosts, and what a guest does at each entry point. -/
/-- A cycle that fetches again leaves no trace. -/
/-- A guest does what `run` says, under supervision. A diverted event goes to `arrive` instead. -/
/-- Run `m` with the current registers as its initial ones. -/
/-- The meaning of an instruction where the processor does not run plainly. -/
/-- While GIF is clear, no breakpoint is enabled until the instruction starts to run. Under a
@[expose] public section
def Virt.afresh (m : Sem Unit) : Sem Unit := do
def Virt.asGuest (run : EntryPoint → Sem Unit) : EntryPoint → Sem Unit
def Virt.cycleWithin (subset : InstrSet) : Sem Unit := do
def Virt.muteBreakpoints : Sem Unit := do
def Virt.onHost (i : Instr) : Sem Unit :=
def Virt.run (i : Instr) : Sem Unit := do
def Virt.runFetched (start : Regs) : Option Instr → Sem Unit
end X86
hypervisor the flag may be a virtual one, which does not do that. -/
module
namespace X86
open Sem
public import X86.Cycle
public import X86.Virt.Svm.GuestInsn
public import X86.Virt.Vmx.GuestInsn
public import X86.Virt.Vmx.Insn
public import X86.Virt.Vmx.Root
