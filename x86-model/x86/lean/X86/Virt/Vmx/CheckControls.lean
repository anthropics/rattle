














      !v.has .enterSmm, !v.has .endDualMonitor]),
      (v.select pages).all fun f => c.aligned 12 (v.get f),
     .pagingWrite, .pagingVerification, .eptpSwitching], [.ept]),
     [e.hasErrorCode == [8, 10, 11, 12, 13, 14, 17].contains vector]),
     [v.settingsAllowed c, (v.get cr3TargetCount).toNat ≤ᵇ c.vmx.cr3TargetLimit,
    (v.get x.2 != 0#64, [v.reaches c 4 x.1 (16 * (v.get x.2).toNat - 1)])
   (.pasidTranslation, [lowPasidDirectory, highPasidDirectory])]
   (.shadowing, [vmreadBitmap, vmwriteBitmap]), (.eptViolationVe, [veInformation]),
   (.subPageWrites, [subPageTable]), (.eptpSwitching, [eptpList]),
   (.tprShadow, [virtualApic]), (.apicAccesses, [apicAccess]), (.pml, [pmlAddress]),
   ([.interruptDelivery], [.interruptExiting]),
   ([.pml, .unrestricted, .modeBasedExecute, .subPageWrites, .tracePhysical, .pebsPhysical, .hlat,
   ([.postedInterrupts], [.interruptDelivery, .acknowledge]),
   ([.saveTimer], [.preemption])]
   ([.tracePhysical], [.loadRtitCtl, .clearRtitCtl]), ([.apicTimer], [.interruptDelivery]),
   ([.x2apicMode, .apicRegisters, .interruptDelivery, .ipiVirtualization], [.tprShadow]),
   (e.valid && e.hasErrorCode, [mayPush, v.fits 16 injectedErrorCode]),
   (e.valid && e.nestedException, [exception, c.vmx.nestedExceptions]),
   (entryMsrLoad, entryMsrLoadCount)]
   (exception, [vector ≤ᵇ 31]),
   (mayPush && !c.vmx.freeErrorCodes,
   (software || systemCall, [length ≤ᵇ 15, length != 0 || c.vmx.emptyInstructions])]
   (systemCall, [vector ≤ᵇ 2, c.has .fred, v.cr4.fred]),
   (v.has .apicTimer, [!v.has .rdtscExiting, v.fits 8 timerVector])] ++
   (v.has .enableVpid, [v.get vpid != 0#64]),
   (v.has .ept, [c.acceptsEptPointer (v.get eptPointer)]),
   (v.has .hlat, [c.aligned 12 (v.get hlatPointer &&& ~~~bitsAt [3, 4])]),
   (v.has .ipiVirtualization, [v.reaches c 3 pidPointerTable (8 * (v.get lastPidPointer).toNat)]),
   (v.has .postedInterrupts, [v.fits 8 notificationVector, c.aligned 6 (v.get postedDescriptor)]),
   (v.has .tprShadow && !v.has .interruptDelivery, [v.fits 4 tprThreshold]),
   (v.has .tscScaling, [v.get tscMultiplier != 0#64]),
   (v.has .x2apicMode, [!v.has .apicAccesses]),
   (v.injects [.nmi], [vector == 2]),
   (v.injectsMonitorTrap, [c.vmx.allows .monitorTrap]),
  [(.ioBitmaps, [ioBitmapA, ioBitmapB]), (.useMsrBitmaps, [msrBitmaps]),
  [([.virtualNmis], [.nmiExiting]), ([.nmiWindow], [.virtualNmis]),
  [(e.valid, [!v.injects [.reserved], Bits.subsetOf (v.get injectedEvent) 0x80002FFF#64]),
  [(exitMsrStore, exitMsrStoreCount), (exitMsrLoad, exitMsrLoadCount),
  [(true,
  c.aligned zeros (v.get field) && (v.get field).toNat + bytes <ᵇ 2 ^ c.physBits
  c.vmx.controls.all fun x => !v.counts x.1 || x.2.admits everyBit (v.get x.1)
  else anyBoolIf (left.any (v.agrees [tprThreshold, primaryControls, virtualApic]))
  else if threshold ≤ᵇ (← loadPhysical 8 v.virtualTpr).field 4 4 then pure true
  if threshold == 0 || !v.hasVirtualTpr c || v.has .apicAccesses || v.has .interruptDelivery
  let e := v.injected
  let exception := v.injects [.hardwareException]
  let length := (v.get injectedLength).toNat
  let mayPush := exception && (!v.has .unrestricted || v.cr0.pe)
  let software := v.injects [.softwareInterrupt, .privilegedException, .softwareException]
  let systemCall := v.injects [.other] && vector != 0
  let threshold := (v.get tprThreshold).field 0 4
  let vector := e.vector.toNat
  msrLists.map fun x =>
  needed.map fun x => (x.1.any v.has, x.2.map v.has)
  then pure true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Checks on the controls. SDM 3C 29.2.1. -/
/-- Any control on the left needs all those on the right. -/
/-- The address is aligned, and so many bytes further on is still an address. -/
@[expose] public section
def controlRules : EntryRules :=
def hasVirtualTpr : Bool := v.has .tprShadow && c.aligned 12 (v.get virtualApic)
def injectionRules : EntryRules :=
def msrListRules : EntryRules :=
def msrLists : List (Nat × Nat) :=
def needed : List (List VmxControl × List VmxControl) :=
def pages : List (VmxControl × List Nat) :=
def reaches (zeros field bytes : Nat) : Bool :=
def settingsAllowed : Bool :=
def thresholdReached (left : Option Vmcs) : Sem Bool := do
end Vmcs
end X86
module
namespace Vmcs
namespace X86
open Insn Sem Virt
public import X86.Virt.Vmx.Check
variable (v : Vmcs) (c : CpuModel)
