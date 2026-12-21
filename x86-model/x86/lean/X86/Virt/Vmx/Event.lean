





































        event := some (event.marked (← g.unblocked during) marks) }
        qualification := ← exceptionInfo e, details := ← asPushed (.exception e)
      (if e.exceptionClass == .doubleFault then { during with event := none } else during)
      busLockDue := r.busLockDue || x.bit PendingDebug.busLock })
      details := [(guestRip, rip), (guestRflags, rflags)] }
      linear := linear, details := [(guestPhysical, f.physical)] }
      nextRip := if x.source == .gate then none else some x.leaving.rip
      resume .active
      setGuest { (← g.afterStep during) with stepTrap := true }
      { VmxExit.plain VmxExit.exception with
    (event.vector != VectorOf.pageFault || matched)
    (g.vmcs.has .modeBasedExecute) (if pushes then some false else during.readsFirst))
    (guestRflags, if ran then withResumeFlag frame.rflags false else frame.rflags)]
    (← g.unblocked during)
    [reason ||| high32, info, linear, physical].zipIdx
    details := [(guestRflags, withResumeFlag (← regs).rflags (← anyBool))] }
    during
    g.exit
    g.exitIfCaught during (.debug .singleStep)
    g.exitOnAccess during (.qualified VmxExit.logFull (← g.marked during (← usuallyZero 64)))
    g.raiseVe during info (← reportedAddress (← orAny linear)) f.physical
    g.savedActivity r during == ActivityState.halted.number
    if !linear then 15 else if x.access.isFetch then 2 else if x.access.stores then 1 else 0
    let inner := r.cr4.fred && during.event.isSome && e.exceptionClass != .doubleFault
    let marks ← if inner && during.event.any (r.notifiedBy ·.1) then anyBool else pure inner
    lockExit := g.lockedBus during, apicWrite := during.apicWrite.or g.apicWrite
    modifyRegs e.report
    noted := 0#64, stepTrap := false, breakTrap := kept
    oneElement := false }
    persistGuest { (← g.afterStep during) with stepTrap := ran, timeout := none }
    persistGuest { g with noted := ← anyOf 0#64 [g.noted &&& ~~~PendingDebug.hits] })
    pure none
    stuckIf (g.vmcs.has .busLockExiting || (← detectsBusLocks))
    timeout := g.timeout.map Timeout.retried }
    touchTask ((← readDescriptor x.target 0 false).systemSegment x.target).table
    touchTask r.tr.table
    when (!g.stepTrap) do
    { during with event := none }
    { setDue (.matched (r.breakpointDue.hits ||| x.slice 0 4)) r with
    { VmxExit.plain VmxExit.eptMisconfigured with details := [(guestPhysical, f.physical)] }
    { VmxExit.qualified VmxExit.eptViolation info with
    { VmxExit.qualified VmxExit.taskSwitch info with
  (g.vmcs.get exceptionBitmap).bit event.vector.toNat ==
  else if (← loadPhysical 32 ((g.vmcs.get veInformation).toNat + 4)) != 0#32 then pure false
  else if during.userInterrupt then anyOf plain (if linear then [4, 3] else [11, 10])
  else if f.suppressVe == some true then showsIf .suppressIgnored f.target.purpose.isTable
  else if f.suppressVe.isNone || during.userInterrupt || f.target.access.isShadow then anyBool
  else pure ((← startRegs).nmiBlocked && !(← regs).nmiBlocked)
  else pure during
  else pure plain
  else pure true
  else when (g.noted != 0#64) (maybe do
  g.excuseWrite during
  g.exit
  g.exit (← g.timeoutExit during) (if untold then { during with event := none } else during)
  g.exit { VmxExit.plain VmxExit.tripleFault with details := [(guestRip, frame.rip)] }
  g.exit { x with details := x.details ++ pushed } during
  g.exitIfCaught during .virtualization
  g.exitOnAccess (← mayHaveLocked during type) (.qualified VmxExit.apicAccess (Bits.zext 64 info))
  g.exitOnAccess during
  if !able then pure false
  if (← regs).cr4.fred then persistGuest { g with noted := 0#64, breakTrap := false }
  if during.event.isSome then pure (if linear then 3 else 10)
  if g.vmcs.iretKeepsBlocking || during.event.isSome then usualBit false
  if type == 1 && during.readsFirst.getD true then anyOf during [{ during with lockedBus := true }]
  if ← shows .vmxOptionsReportFree then anyBits n else pure 0#n
  if ← showsIf .vmxReportsFree marking then do return la.splice 0 (← anyBits 12) else pure la
  let able := g.vmcs.has .eptViolationVe && (← regs).cr0.pe && during.event.isNone
  let acc := f.target.access
  let apart ← if during.userInterrupt then anyBool else pure false
  let area := (g.vmcs.get veInformation).toNat
  let event ← eventWord .hardwareException (.exception e)
  let frame ← Delivery.savedFrame (.exception .doubleFault) (← regs).cs.selector
  let frame ← Delivery.savedFrame e r.cs.selector
  let halts := ActivityState.ofStop (some s) == .halted
  let held := r.trapDue && during.event.any (r.notifiedBy ·.1) &&
  let info := ((← usuallyZero 64).setBit 0 (← shows .timeoutLosesGuest)).setBit 12
  let info := (Bits.zext 64 x.target.toBits).splice 30 (sourceNumber x.source)
  let info := Bits.ofBool 1 apart ++ Bits.ofNat 4 type ++ offset
  let info ← g.marked during (← f.qualification (g.vmcs.get eptPointer) (← cpu).vmx.eptVpid
  let kept ← showsIf .debugTrapsInexact waits
  let la := t.base + Bits.ofNat 64 (← anyUpTo (min t.limit.toNat 0x6B))
  let linear := f.linear (← blurred f address)
  let linear := x.purpose.isPage
  let lost ← showsIf .debugTrapsInexact r.delivering.isSome
  let marking := f.target.purpose.isTable && f.target.access.stores
  let matched := (event >>> 32) &&& g.vmcs.get pageFaultMask == g.vmcs.get pageFaultMatch
  let notified := during.event.any (r.notifiedBy ·.1) && r.virt.injected.isNone
  let offset ← if type <ᵇ 10 then pure (Bits.ofNat 12 x.address) else anyBits 12
  let plain :=
  let pushed ← flagsAsPushed during
  let pushed ← Sem.mapM (asPushed ·.1) during.event.toList
  let pushes := during.event.isSome && acc.kind == .write && acc.privilege != .implicit
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let ran := during.event.isNone && halts && (← regs).stepsInstructions
  let ran := lost || (e.byInstruction && r.virt.injected.isNone)
  let reason := reasonWord VmxExit.eptViolation false
  let rflags := withResumeFlag r.rflags x.leaving.systemFlags.rf
  let rip := if during.event.all (·.1.byInstruction) then r.rip else x.leaving.rip
  let steps := g.vmcs.has .monitorTrap
  let traps ← if notified then anyBoolIf steps else pure steps
  let type ← accessType during x
  let untold ← showsIf .timeoutLosesEvent during.event.isSome
  let waits := g.breakTrap && e.vector != VectorOf.debug && !r.cr4.fred
  let x ← g.stillNoted
  match f.cause with
  maybe setResumeFlag
  persistGuest { (← g.owedFor during) with
  pure (cause.alone (← currentHits r cause) r.busLockDue)
  pure (pushed.flatten.filter (·.1 == guestRflags))
  pure (some ((← eventWord e.kind e).marked (← g.unblocked (.start .active)) false))
  pure [(guestRip, frame.rip),
  pure { (← g.owedFor during) with mtfExit := traps }
  pure { g with
  pure { VmxExit.qualified VmxExit.instructionTimeout info with
  raise .virtualization
  return (info.setBit 12 (← g.unblocked during)).setBit 16 during.userInterrupt
  Sem.forM (fun x => storePhysical (area + 8 * x.2) x.1)
  setGuest (← (← g.awoken).afterStep during)
  settleNestedFault (← regs)
  storePhysical (area + 32) (Bits.zext 16 (g.vmcs.get eptpIndex))
  void (lift (Physical.translate la ⟨← anyOf .read [.write], .implicit, .b32⟩))
  when (during.began == .active || during.event.isSome) do
  when (e.vector == VectorOf.debug) g.recallNoted
  when (g.catches event) do
  when (x != 0#64) (persist fun r =>
  when (← g.converts during f) do
  when during.event.isNone (if during.userInterrupt then maybe setResumeFlag else setResumeFlag)
  when held (maySkip halt)
  whenShown .taskFaultsBeforeExit do
  | .apicPage => g.onApicAccess during f.target
  | .call => 0#2
  | .debug .singleStep => do
  | .debug cause => do return some (← debugQualification cause)
  | .gate => 3#2
  | .iret => 1#2
  | .jump => 2#2
  | .logFull => do
  | .misconfigured => g.exitOnAccess during
  | .notPresent | .permissions | .misplaced => g.onViolation during address f
  | .pageFault address _ (.nested f) => g.onNestedFault during address f
  | .pageFault address _ _ => do return some (← reportedAddress address)
  | .rmw .lock _ _ => when during.apicWrite.isSome do
  | .timedOut => g.onTimeout during
  | .virt (.notify (.exit (.vmx x))) => g.exit x during
  | .virt (.notify (.taskSwitch x)) => g.taskExit during x
  | .virt (.notify (.writesApic _)) => when during.apicWrite.isNone checkLeases
  | _ => pure ()
  | e => do
  | e => g.exitIfCaught during e
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Faults, task switches and shutdown in VMX non-root operation.
/-- A delivery that is cut short leaves RIP alone. SDM 3C 30.1. -/
/-- A user interrupt's access may be reported as an instruction's. SDM 3C Table 30-6. -/
/-- A write other than a plain store may have locked the bus. -/
/-- An instruction or a delivery is over. A notification of user interrupts need not count as a
/-- An instruction that enters or leaves the kernel may drop `noted`, or only its breakpoint hits.
/-- Before a debug exception. -/
/-- Bit 12 tells of unblocked NMIs, and bit 16 that no instruction made the access. -/
/-- Bit 16 may stay clear (Intel erratum SPR63). -/
/-- CR2 and DR6 are left alone. -/
/-- Exit if the host takes the fault. A new single-step trap waits its turn at the boundary. -/
/-- Posted interrupts may leave a guest halted without a step. Only HLT still owes its step. -/
/-- RIP and RF as a handler would find them. RF may be lost (Intel erratum EMR8). -/
/-- Runs on the final registers of an instruction or a delivery. A notification that met a
/-- Runs on the saved registers before each request. Whether a locked write to the virtual APIC
/-- SDM 3C Table 28-23. -/
/-- The manual does not settle user interrupts or addresses beyond the tables, and a shadow stack
/-- The offset may be wrong when a flag is set in a table (Intel erratum HSD68). -/
/-- What is owed for an instruction or a delivery, even if it faults. -/
/-- Whether an IRET that is cut short let NMIs in again. -/
@[expose] public section
breakpoint may leave the guest halted until the trap. -/
def accessType (during : ExitContext) (x : GuestAccess) : Sem Nat :=
def afterStep (during : ExitContext) : Sem VmxGuest := do
def asPushed (e : Interrupt) : Sem VmcsFields := do
def blurred (f : NestedFault) (la : Bits 64) : Sem (Bits 64) := do
def catches (event : EventWord) : Bool :=
def converts (during : ExitContext) (f : NestedFault) : Sem Bool := do
def debugQualification (cause : DebugCause) : Sem (Bits 64) := do
def exceptionInfo : Exception → Sem (Option (Bits 64))
def exitIfCaught (during : ExitContext) (e : Exception) : Sem Unit := do
def exitOnAccess (during : ExitContext) (x : VmxExit) : Sem Unit := do
def flagsAsPushed (during : ExitContext) : Sem VmcsFields := do
def marked (during : ExitContext) (info : Bits 64) : Sem (Bits 64) := do
def mayDropNoted : Sem Unit := do
def mayHaveLocked (during : ExitContext) (type : Nat) : Sem ExitContext :=
def onApicAccess (during : ExitContext) (x : GuestAccess) : Sem Unit := do
def onDone (during : ExitContext) : Sem Unit := do
def onException (during : ExitContext) : Exception → Sem Unit
def onNestedFault (during : ExitContext) (address : Bits 64) (f : NestedFault) : Sem Unit :=
def onRequest (during : ExitContext) : Req → Sem Unit
def onShutdown (during : ExitContext) : Sem Unit := do
def onStop (during : ExitContext) (s : Stop) : Sem Unit := do
def onTimeout (during : ExitContext) : Sem Unit := do
def onViolation (during : ExitContext) (address : Bits 64) (f : NestedFault) : Sem Unit := do
def owedFor (during : ExitContext) : Sem VmxGuest := do
def raiseVe (during : ExitContext) (info linear physical : Bits 64) : Sem Unit := do
def recallNoted : Sem Unit := do
def signalWord (e : Interrupt) : Sem (Option (Bits 64)) := do
def sourceNumber : TaskSource → Bits 2
def taskExit (during : ExitContext) (x : TaskRequest) : Sem Unit := do
def timeoutExit (during : ExitContext) : Sem VmxExit := do
def touchTask (t : SystemTable) : Sem Unit := maybe do
def unblocked (during : ExitContext) : Sem Bool := do
def usuallyZero (n : Nat) : Sem (Bits n) := do
end VmxGuest
end X86
FRED drops pending traps. -/
locks the bus is not modelled. -/
may have been left busy. SDM 3C 28.5.8.1. -/
module
monitor-trap step unless injected. -/
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs
public import X86.Virt.Vmx.Apic
SDM 3C 28.2, 28.4, 28.5 and 30.2. -/
variable (g : VmxGuest)
