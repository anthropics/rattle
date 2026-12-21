-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Apic

/-! Faults, task switches and shutdown in VMX non-root operation.
SDM 3C 28.2, 28.4, 28.5 and 30.2. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

namespace VmxGuest
variable (g : VmxGuest)

/-- An instruction that enters or leaves the kernel may drop `noted`, or only its breakpoint hits.
FRED drops pending traps. -/
def mayDropNoted : Sem Unit := do
  if (← regs).cr4.fred then persistGuest { g with noted := 0#64, breakTrap := false }
  else when (g.noted != 0#64) (maybe do
    persistGuest { g with noted := ← anyOf 0#64 [g.noted &&& ~~~PendingDebug.hits] })

/-- Before a debug exception. -/
def recallNoted : Sem Unit := do
  let x ← g.stillNoted
  when (x != 0#64) (persist fun r =>
    { setDue (.matched (r.breakpointDue.hits ||| x.slice 0 4)) r with
      busLockDue := r.busLockDue || x.bit PendingDebug.busLock })

/-- What is owed for an instruction or a delivery, even if it faults. -/
def owedFor (during : ExitContext) : Sem VmxGuest := do
  g.excuseWrite during
  pure { g with
    lockExit := g.lockedBus during, apicWrite := during.apicWrite.or g.apicWrite
    oneElement := false }

/-- An instruction or a delivery is over. A notification of user interrupts need not count as a
monitor-trap step unless injected. -/
def afterStep (during : ExitContext) : Sem VmxGuest := do
  let r ← regs
  let steps := g.vmcs.has .monitorTrap
  let notified := during.event.any (r.notifiedBy ·.1) && r.virt.injected.isNone
  let traps ← if notified then anyBoolIf steps else pure steps
  pure { (← g.owedFor during) with mtfExit := traps }

/-- Whether an IRET that is cut short let NMIs in again. -/
def unblocked (during : ExitContext) : Sem Bool := do
  if g.vmcs.iretKeepsBlocking || during.event.isSome then usualBit false
  else pure ((← startRegs).nmiBlocked && !(← regs).nmiBlocked)

def debugQualification (cause : DebugCause) : Sem (Bits 64) := do
  let r ← regs
  pure (cause.alone (← currentHits r cause) r.busLockDue)

/-- CR2 and DR6 are left alone. -/
def exceptionInfo : Exception → Sem (Option (Bits 64))
  | .pageFault address _ _ => do return some (← reportedAddress address)
  | .debug cause => do return some (← debugQualification cause)
  | e => do
    modifyRegs e.report
    pure none

def catches (event : EventWord) : Bool :=
  let matched := (event >>> 32) &&& g.vmcs.get pageFaultMask == g.vmcs.get pageFaultMatch
  (g.vmcs.get exceptionBitmap).bit event.vector.toNat ==
    (event.vector != VectorOf.pageFault || matched)

/-- RIP and RF as a handler would find them. RF may be lost (Intel erratum EMR8). -/
def asPushed (e : Interrupt) : Sem VmcsFields := do
  let r ← regs
  let frame ← Delivery.savedFrame e r.cs.selector
  let lost ← showsIf .debugTrapsInexact r.delivering.isSome
  let ran := lost || (e.byInstruction && r.virt.injected.isNone)
  pure [(guestRip, frame.rip),
    (guestRflags, if ran then withResumeFlag frame.rflags false else frame.rflags)]

/-- A delivery that is cut short leaves RIP alone. SDM 3C 30.1. -/
def flagsAsPushed (during : ExitContext) : Sem VmcsFields := do
  let pushed ← Sem.mapM (asPushed ·.1) during.event.toList
  pure (pushed.flatten.filter (·.1 == guestRflags))

def exitIfCaught (during : ExitContext) (e : Exception) : Sem Unit := do
  when (e.vector == VectorOf.debug) g.recallNoted
  let r ← regs
  let event ← eventWord .hardwareException (.exception e)
  when (g.catches event) do
    let inner := r.cr4.fred && during.event.isSome && e.exceptionClass != .doubleFault
    let marks ← if inner && during.event.any (r.notifiedBy ·.1) then anyBool else pure inner
    g.exit
      { VmxExit.plain VmxExit.exception with
        qualification := ← exceptionInfo e, details := ← asPushed (.exception e)
        event := some (event.marked (← g.unblocked during) marks) }
      (if e.exceptionClass == .doubleFault then { during with event := none } else during)
  let waits := g.breakTrap && e.vector != VectorOf.debug && !r.cr4.fred
  let kept ← showsIf .debugTrapsInexact waits
  persistGuest { (← g.owedFor during) with
    noted := 0#64, stepTrap := false, breakTrap := kept
    timeout := g.timeout.map Timeout.retried }

/-- The offset may be wrong when a flag is set in a table (Intel erratum HSD68). -/
def blurred (f : NestedFault) (la : Bits 64) : Sem (Bits 64) := do
  let marking := f.target.purpose.isTable && f.target.access.stores
  if ← showsIf .vmxReportsFree marking then do return la.splice 0 (← anyBits 12) else pure la

/-- Bit 12 tells of unblocked NMIs, and bit 16 that no instruction made the access. -/
def marked (during : ExitContext) (info : Bits 64) : Sem (Bits 64) := do
  return (info.setBit 12 (← g.unblocked during)).setBit 16 during.userInterrupt

def exitOnAccess (during : ExitContext) (x : VmxExit) : Sem Unit := do
  let pushed ← flagsAsPushed during
  when during.event.isNone (if during.userInterrupt then maybe setResumeFlag else setResumeFlag)
  g.exit { x with details := x.details ++ pushed } during

/-- The manual does not settle user interrupts or addresses beyond the tables, and a shadow stack
may have been left busy. SDM 3C 28.5.8.1. -/
def converts (during : ExitContext) (f : NestedFault) : Sem Bool := do
  let able := g.vmcs.has .eptViolationVe && (← regs).cr0.pe && during.event.isNone
  if !able then pure false
  else if (← loadPhysical 32 ((g.vmcs.get veInformation).toNat + 4)) != 0#32 then pure false
  else if f.suppressVe == some true then showsIf .suppressIgnored f.target.purpose.isTable
  else if f.suppressVe.isNone || during.userInterrupt || f.target.access.isShadow then anyBool
  else pure true

/-- SDM 3C Table 28-23. -/
def raiseVe (during : ExitContext) (info linear physical : Bits 64) : Sem Unit := do
  let area := (g.vmcs.get veInformation).toNat
  let reason := reasonWord VmxExit.eptViolation false
  Sem.forM (fun x => storePhysical (area + 8 * x.2) x.1)
    [reason ||| high32, info, linear, physical].zipIdx
  storePhysical (area + 32) (Bits.zext 16 (g.vmcs.get eptpIndex))
  settleNestedFault (← regs)
