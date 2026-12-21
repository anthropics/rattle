
















      clearResumeFlag
      Vme.deliver vector
    (maybe (exitFor VmxExit.busLock))
    (maybe (interruptFor VmxExit.nmiWindow))
    Delivery.afterHiddenExit
    Delivery.run e
    else otherwise
    exitFor code
    g.exitIfDue
    if !(← Vme.takes vector) then Delivery.enter (.software .interrupt vector) else do
    if due then g.throughApic .other ({ g with deepWait := none }.deliverVirtual stopped)
    let due := g.takesInterruptWindow (← regs)
    persist fun r => { r with interruptShadow := .none }
    persistGuest (← next.changingApic next.endNotification)
    persistGuest next
    Sem.forM g.finishWrite g.apicWrite.toList
    UserDelivery.process (if g.vmcs.inState .halted then some .halted else none)
    UserDelivery.process stopped
  Delivery.afterHiddenExit
  Delivery.run (.injected ⟨.exception, event.vector, event.errorCode, exceptionClass⟩)
  Delivery.run (if blocks then .nmi 0#16 else .injected ⟨.nmi, VectorOf.nmi, none, .benign⟩)
  else do
  if !(← regs).notifiedBy (.external vector) then Delivery.run (.external vector) else do
  if (← regs).notifiedBy e then do
  if g.injecting then g.throughApic .other g.inject else do
  let blocks := virtual || (← showsIf .injectedNmiBlocks !(virtual || (← regs).cr4.fred))
  let counts ← showsIf .injectedControlFaultCounts (vector == 21)
  let e := Interrupt.external g.rvi
  let ended ← g.endService
  let event := g.vmcs.injected
  let exceptionClass ← injectedClass event.vector.toNat
  let exitFor := fun code => vmExit (.vmx (.plain code))
  let extra : InjectedData := ⟨g.vmcs.get injectedData, event.nestedException⟩
  let hidden ← anyBoolIf (vector == 20 && (← cpu).has .hypervisor)
  let interruptFor := fun code => do
  let next := r.addressWidth.wrap (r.rip + g.vmcs.get injectedLength)
  let next := { g with apicWrite := none }
  let next ← g.changingApic g.takeRequested
  let r ← regs
  let r ← regs
  let used := vector <ᵇ 20 || (vector == 20 && (← cpu).vmx.hasField eptpIndex)
  let vector := event.vector
  let virtual := g.vmcs.has .virtualNmis
  match event.kind with
  modifyRegs fun r => { r with rip := next, interruptShadow := .none }
  modifyRegs fun s => { s with rip := next, interruptShadow := .none }
  notifyHost (.delivering (.software .interrupt vector) next)
  persistGuest { g with injecting := false }
  persistVirt fun v => { v with injected := some extra }
  pure (if used || counts || hidden then .ofVector vector else .benign)
  pure (if ← shows .notificationHidesRequest then ended else ended.evaluate)
  raiseIf (g.trapDue r) (.debug (if g.stepTrap then .singleStep else .memory))
  resume .active
  Sem.forM (fun x => maySkip (g.apic.write x 0#32)) [VirtualApic.eoi, VirtualApic.eoi + 4]
  Sem.forM (fun x => vmExit (.vmx x)) g.trapExit.toList
  setGuest (← next.changingApic (next.emulateWrite offset))
  watchingAccesses .debugTrapsInexact (Delivery.enter e)
  watchingAccesses .debugTrapsInexact do
  when (!g.delaysExits && r.interruptShadow == .sti && g.awaitsNmiWindow r)
  when (g.lockExit && g.trapExit.any (·.code == VmxExit.tprThreshold))
  when (g.nmiWindowOpen r) (interruptFor VmxExit.nmiWindow)
  when (g.takesInterruptWindow r && !g.recognized) (interruptFor VmxExit.interruptWindow)
  when (← g.expired) (interruptFor VmxExit.preemption)
  when (← timesOut g.timeout) do vmExit (.vmx (← g.timeoutExit (.start .active)))
  when g.deepWait.isSome do persistGuest (← g.awoken)
  when g.lockExit (exitFor VmxExit.busLock)
  when g.mtfExit (exitFor VmxExit.monitorTrap)
  { g with injecting := false }.mayDropNoted
  | .external => g.injectExternal vector
  | .hardwareException => injectException event
  | .nmi => g.injectNmi
  | .other => deliverSoftware (.software .systemCall vector) next
  | .privilegedException => deliverSoftware (.injected ⟨.int1, vector, none, .benign⟩) next
  | .reserved => stuck .system
  | .softwareException => deliverSoftware (.software .trap vector) next
  | .softwareInterrupt => injectInt vector next
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a guest is owed between instructions. SDM 3C 28.2, 28.5, 29.6 and 29.7. -/
/-- A notification of user interrupts is ended at once. SDM 3C 32.2.2 and 32.2.3. -/
/-- An event that stands for an instruction returns to `next`. -/
/-- Beyond SDM 3C 32.2.3, EOI and the word above it may be cleared, and the next request is
/-- IOPL is not checked. -/
/-- Most urgent first. The exits for a bus lock and for the TPR threshold are not ranked. -/
/-- Vectors above 20 are benign, and so is 20 where #VE does not exist (SDM 3C 29.6.1.1), which a
@[expose] public section
def boundary (stopped : Option Stop) (otherwise : Sem Unit) : Sem Unit :=
def deliverVirtual (stopped : Option Stop) : Sem Unit := do
def endNotification : Sem VmxGuest := do
def exitIfDue : Sem Unit := do
def finishWrite (offset : Nat) : Sem Unit := do
def inject : Sem Unit := do
def injectedClass (vector : Nat) : Sem ExceptionClass := do
def injectException (event : EventWord) : Sem Unit := do
def injectExternal (vector : Bits 8) : Sem Unit := do
def injectInt (vector : Bits 8) (next : Bits 64) : Sem Unit := do
def injectNmi : Sem Unit := do
def Virt.deliverSoftware (e : Interrupt) (next : Bits 64) : Sem Unit := do
end VmxGuest
end X86
hypervisor may hide. Vector 21 may be contributory. -/
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs
public import X86.Delivery.UserDelivery
public import X86.Insn.System.Virtual8086
public import X86.Virt.Vmx.ApicAccess
usually seen at once. -/
variable (g : VmxGuest)
