













      delivering := some e.exceptionClass }
      interruptShadow := .none
      let tag ← anyBits 7
      nmiBlocked := r.nmiBlocked || e.isNmi
      persist fun r => { r with cr2 := r.cr2.splice 57 tag }
    discardPrefetch
    drain
    maybe persistResumeFlag
    raise (.alignmentCheck (e.setsExt && (← anyBool)))
    stop .shutdown
    when (← losesTag address) do
    when e.isDoubleFault (maybe (stuck .system))
    { resetDue (r.trapPending && r.interruptShadow == .movSs && !dropped) r with
  drain
  dropFaulted e
  forgetTag e
  let drain := unlessShown (keepsBuffer e) (fence .drain)
  let dropped := (← regs).trapDue && !(← showsIf .heldTrapFree (← regs).trapDue)
  let r ← regs
  let stepping := (← startRegs).systemFlags.tf && (← regs).debug.debugCtl.btf
  match (← regs).mode with
  match e.escalate ((← regs).delivering.getD .benign) with
  modifyRegs fun r => { r with delivering := none }
  notifyHost (.delivering e (← regs).rip)
  notifyHost .delivered
  onFault (enterByMode e) (raiseDuring e)
  persist fun r =>
  persist fun r => e.report r
  pure ((← showsIf .faultTagFree r.efer.uaie) || (r.efer.uaie && Segmentation.tagged r address))
  reportDebug e
  unlessShown .interruptKeepsPrefetch (fence .discardPrefetch)
  unlessShown .interruptKeepsPrefetch do
  watchingAccesses .systemTrapsInexact (enter e)
  when ((← cpu).has .hypervisor) (maybe persistResumeFlag)
  when (isDebug e) (modifyRegs (setDue .no))
  whenShownIf .kernelBranchStepFree (stepping && (← quirk .interruptIsBranch)) singleStepTrap
  | .alignmentCheck _ => do
  | .exception (.debug _) => true
  | .exception (.pageFault _ _ _) => .pageFaultKeepsBuffer
  | .exception (.pageFault address _ _) => do
  | .real16 | .real32 => enterReal e
  | .v86 | .wideV86 | .protected16 | .protected32 => enterProtected e
  | _ => .deliveryKeepsBuffer
  | _ => do if (← regs).cr4.fred then Fred.enter e else enterLong e
  | _ => false
  | _ => pure ()
  | fault => raise fault
  | none => do
  | some next => run (.exception next)
(IDT), switch to the handler's privilege level and stack, save where to return to, and jump.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Delivering an interrupt is a forced call: look the vector up in the interrupt descriptor table
/-- A debug handler also receives the trap that a load of SS held back. -/
/-- An exit to a hypervisor may have left RF set. SDM 3C 30.3.3. -/
/-- Deliver an exception or hardware interrupt. The manuals drain the buffer here (SDM 3A 14.10, APM
/-- Deliver the exception or a double fault, or shut down, which may set RF. SDM 3C 30.3.3. -/
/-- The manuals differ on whether an alignment fault is marked external, and on what it does
/-- Whether a page fault shows any value in place of AMD's tag, as it may for an access that ran
2 7.5.1), but processors may not. -/
8.2.17. -/
@[expose] public section
def afterHiddenExit : Sem Unit := do
def afterRaise (e : Exception) : Sem Unit := do
def enter (e : Interrupt) : Sem Unit := do
def enterByMode (e : Interrupt) : Sem Unit := do
def forgetTag : Interrupt → Sem Unit
def isDebug : Interrupt → Bool
def keepsBuffer : Interrupt → Choice
def losesTag (address : Bits 64) : Sem Bool := do
def raiseDuring (e : Interrupt) : Exception → Sem Unit
def run (e : Interrupt) : Sem Unit := do
Delivery reads and writes memory, so it can itself fault. SDM 3A 7.14 and 2A INT n, APM 2 8.9. -/
during a double fault, so that case may be stuck. SDM 3A 7.15 (vectors 8, 17), APM 2 8.2.9 and
end Delivery
end X86
into the tag's bits. APM 2 5.10.3. -/
module
namespace Delivery
namespace X86
open Sem
public import X86.Delivery.FredDelivery
public import X86.Delivery.LegacyDelivery
public import X86.Delivery.LongDelivery
public import X86.Sem.Progress
