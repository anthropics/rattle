
























   (functionControls, [secondary, functions]), (secondaryExitControls, [secondaryExit])]
   apicTimer, pebsPhysical, reportBusyStack, seamTelemetry]
   busLockExiting, loadiwkeyExiting, enableMsrLists, virtualSpecCtrl, enablePbndkb,
   concealInGuest, enableXsaves, modeBasedExecute, tscScaling, enableUserWait, enablePconfig,
   cr3StoreExiting, tertiary, cr8LoadExiting, cr8StoreExiting, tprShadow, nmiWindow,
   eptpSwitching, saveDebug, host64, loadHostPerf, acknowledge, savePat, loadHostPat, saveEfer,
   hltExiting, invlpgExiting, mwaitExiting, rdpmcExiting, rdtscExiting, cr3LoadExiting,
   interruptDelivery, shadowing, pml, eptViolationVe, ipiVirtualization, instructionTimeout,
   loadBndcfgs, concealAtEntry, loadRtitCtl, loadUinv, loadGuestCet, loadLbrCtl, loadGuestPkrs,
   loadDebug, guest64, enterSmm, endDualMonitor, loadGuestPerf, loadGuestPat, loadGuestEfer,
   loadGuestFred, loadGuestSpecCtrl, postedInterrupts, apicAccesses, x2apicMode, apicRegisters,
   loadHostCet, loadHostPkrs, savePerf, secondaryExit, saveFred, loadHostFred, loadHostSpecCtrl,
   loadHostEfer, saveTimer, clearBndcfgs, concealAtExit, clearRtitCtl, clearLbrCtl, clearUinv,
   movDrExiting, ioExiting, ioBitmaps, monitorTrap, useMsrBitmaps, monitorExiting, pauseExiting,
   pagingWrite]
   pauseLoopExiting, rdrandExiting, enableInvpcid, functions, enclsExits, rdseedExiting,
   secondary, ept, tableExiting, enableRdtscp, enableVpid, wbinvdExiting, unrestricted,
   ⟨enclsExiting, 1, [.enclsExits]⟩, ⟨subPageTable, 1, [.subPageWrites]⟩,
   ⟨eptpIndex, 1, [.eptViolationVe]⟩, ⟨hlatPrefixSize, 1, [.hlat]⟩,
   ⟨eptpList, 1, [.eptpSwitching]⟩, ⟨vmreadBitmap, 2, [.shadowing]⟩,
   ⟨eptPointer, 1, [.ept]⟩, ⟨eoiExitBitmaps, 4, [.interruptDelivery]⟩,
   ⟨guestBndcfgs, 1, [.loadBndcfgs, .clearBndcfgs]⟩,
   ⟨guestCet, 3, [.loadGuestCet]⟩, ⟨hostCet, 3, [.loadHostCet]⟩]
   ⟨guestCr0, 20, []⟩, ⟨hostCr0, 12, []⟩]
   ⟨guestInterruptStatus, 1, [.interruptDelivery]⟩, ⟨pmlIndex, 1, [.pml]⟩,
   ⟨guestLimit .es, 22, []⟩, ⟨hostSysenterCs, 1, []⟩, ⟨cr0Mask, 8, []⟩, ⟨exitQualification, 6, []⟩,
   ⟨guestPat, 1, [.loadGuestPat, .savePat]⟩, ⟨guestEfer, 1, [.loadGuestEfer, .saveEfer]⟩,
   ⟨guestPerfControl, 1, [.loadGuestPerf]⟩, ⟨guestPdpte0, 4, [.ept]⟩,
   ⟨guestPhysical, 1, [.ept]⟩, ⟨msrData, 1, [.enableMsrLists]⟩,
   ⟨guestPkrs, 1, [.loadGuestPkrs]⟩, ⟨guestFred 0, 8, [.loadGuestFred, .saveFred]⟩,
   ⟨guestRtitCtl, 1, [.loadRtitCtl, .clearRtitCtl]⟩, ⟨guestLbrCtl, 1, [.loadLbrCtl, .clearLbrCtl]⟩,
   ⟨guestSpecCtrl, 1, [.loadGuestSpecCtrl]⟩, ⟨guestDeadline, 1, [.apicTimer]⟩,
   ⟨guestUinv, 1, [.clearUinv, .loadUinv]⟩, ⟨msrBitmaps, 1, [.useMsrBitmaps]⟩,
   ⟨hostFred 0, 8, [.loadHostFred]⟩, ⟨hostSpecCtrl, 1, [.loadHostSpecCtrl]⟩,
   ⟨hostPat, 1, [.loadHostPat]⟩, ⟨hostEfer, 1, [.loadHostEfer]⟩,
   ⟨hostPerfControl, 1, [.loadHostPerf]⟩, ⟨hostPkrs, 1, [.loadHostPkrs]⟩,
   ⟨lastPidPointer, 1, [.ipiVirtualization]⟩, ⟨timerVector, 1, [.apicTimer]⟩,
   ⟨lowPasidDirectory, 2, [.pasidTranslation]⟩, ⟨sharedEptPointer, 1, [.seamWidth]⟩,
   ⟨pauseGap, 2, [.pauseLoopExiting]⟩, ⟨timeoutControl, 1, [.instructionTimeout]⟩,
   ⟨pconfigExiting, 1, [.enablePconfig]⟩, ⟨hlatPointer, 1, [.hlat]⟩,
   ⟨pidPointerTable, 1, [.ipiVirtualization]⟩, ⟨secondaryExitControls, 1, [.secondaryExit]⟩,
   ⟨pmlAddress, 1, [.pml]⟩, ⟨virtualApic, 1, [.tprShadow]⟩, ⟨apicAccess, 1, [.apicAccesses]⟩,
   ⟨postedDescriptor, 1, [.postedInterrupts]⟩, ⟨functionControls, 1, [.functions]⟩,
   ⟨seamKeyId, 1, [.seamWidth]⟩, ⟨preemptionTimer, 1, [.preemption]⟩,
   ⟨specCtrlMask, 2, [.virtualSpecCtrl]⟩, ⟨deadlineShadow, 1, [.apicTimer]⟩,
   ⟨tprThreshold, 1, [.tprShadow]⟩, ⟨secondaryControls, 1, [.secondary]⟩,
   ⟨tscMultiplier, 1, [.tscScaling]⟩, ⟨tertiaryControls, 1, [.tertiary]⟩,
   ⟨tscOffset, 1, []⟩, ⟨linkPointer, 2, []⟩, ⟨pinControls, 14, []⟩, ⟨instructionError, 8, []⟩,
   ⟨veInformation, 1, [.eptViolationVe]⟩, ⟨xssExiting, 1, [.enableXsaves]⟩,
  ((VmxControl.activators.lookup field).getD []).all fun c => (v.get c.field).bit c.bit
  (field bit : Nat)
  (first count : Nat)
  [(secondaryControls, [secondary]), (tertiaryControls, [tertiary]),
  [interruptExiting, nmiExiting, virtualNmis, preemption, interruptWindow, tscOffsetting,
  [pasidTranslation, subPageWrites, tracePhysical, hlat, pagingVerification, seamWidth,
  [⟨guestSelector .es, 8, []⟩, ⟨hostEsSelector, 7, []⟩, ⟨ioBitmapA, 2, []⟩, ⟨exitMsrStore, 4, []⟩,
  [⟨vpid, 1, [.enableVpid]⟩, ⟨notificationVector, 1, [.postedInterrupts]⟩,
  needs : List VmxControl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The controls in a VMCS, and the fields that exist only with a control.
/-- An entry checks these, and is stuck if it passes with one of them on. -/
/-- Consecutive fields that exist if the processor allows one of the controls. -/
/-- Entering with any other control changed from its default is stuck. -/
/-- The controls that must be on for a field of controls to count. -/
@[expose] public section
def acknowledge : VmxControl := ⟨exitControls, 15⟩
def activators : List (Nat × List VmxControl) :=
def apicAccesses : VmxControl := ⟨secondaryControls, 0⟩
def apicRegisters : VmxControl := ⟨secondaryControls, 8⟩
def apicTimer : VmxControl := ⟨tertiaryControls, 8⟩
def basicRuns : List Run :=
def busLockExiting : VmxControl := ⟨secondaryControls, 30⟩
def checkedOnly : List VmxControl :=
def clearBndcfgs : VmxControl := ⟨exitControls, 23⟩
def clearLbrCtl : VmxControl := ⟨exitControls, 26⟩
def clearRtitCtl : VmxControl := ⟨exitControls, 25⟩
def clearUinv : VmxControl := ⟨exitControls, 27⟩
def concealAtEntry : VmxControl := ⟨entryControls, 17⟩
def concealAtExit : VmxControl := ⟨exitControls, 24⟩
def concealInGuest : VmxControl := ⟨secondaryControls, 19⟩
def counts (v : Vmcs) (field : Nat) : Bool :=
def cr3LoadExiting : VmxControl := ⟨primaryControls, 15⟩
def cr3StoreExiting : VmxControl := ⟨primaryControls, 16⟩
def cr8LoadExiting : VmxControl := ⟨primaryControls, 19⟩
def cr8StoreExiting : VmxControl := ⟨primaryControls, 20⟩
def enableInvpcid : VmxControl := ⟨secondaryControls, 12⟩
def enableMsrLists : VmxControl := ⟨tertiaryControls, 6⟩
def enablePbndkb : VmxControl := ⟨tertiaryControls, 9⟩
def enablePconfig : VmxControl := ⟨secondaryControls, 27⟩
def enableRdtscp : VmxControl := ⟨secondaryControls, 3⟩
def enableUserWait : VmxControl := ⟨secondaryControls, 26⟩
def enableVpid : VmxControl := ⟨secondaryControls, 5⟩
def enableXsaves : VmxControl := ⟨secondaryControls, 20⟩
def enclsExits : VmxControl := ⟨secondaryControls, 15⟩
def endDualMonitor : VmxControl := ⟨entryControls, 11⟩
def enterSmm : VmxControl := ⟨entryControls, 10⟩
def ept : VmxControl := ⟨secondaryControls, 1⟩
def eptpSwitching : VmxControl := ⟨functionControls, 0⟩
def eptViolationVe : VmxControl := ⟨secondaryControls, 18⟩
def functions : VmxControl := ⟨secondaryControls, 13⟩
def guest64 : VmxControl := ⟨entryControls, 9⟩
def has (v : Vmcs) (c : VmxControl) : Bool := (v.get c.field).bit c.bit && v.counts c.field
def hlat : VmxControl := ⟨tertiaryControls, 1⟩
def hltExiting : VmxControl := ⟨primaryControls, 7⟩
def host64 : VmxControl := ⟨exitControls, 9⟩
def instructionTimeout : VmxControl := ⟨secondaryControls, 31⟩
def interruptDelivery : VmxControl := ⟨secondaryControls, 9⟩
def interruptExiting : VmxControl := ⟨pinControls, 0⟩
def interruptWindow : VmxControl := ⟨primaryControls, 2⟩
def invlpgExiting : VmxControl := ⟨primaryControls, 9⟩
def ioBitmaps : VmxControl := ⟨primaryControls, 25⟩
def ioExiting : VmxControl := ⟨primaryControls, 24⟩
def ipiVirtualization : VmxControl := ⟨tertiaryControls, 4⟩
def loadBndcfgs : VmxControl := ⟨entryControls, 16⟩
def loadDebug : VmxControl := ⟨entryControls, 2⟩
def loadGuestCet : VmxControl := ⟨entryControls, 20⟩
def loadGuestEfer : VmxControl := ⟨entryControls, 15⟩
def loadGuestFred : VmxControl := ⟨entryControls, 23⟩
def loadGuestPat : VmxControl := ⟨entryControls, 14⟩
def loadGuestPerf : VmxControl := ⟨entryControls, 13⟩
def loadGuestPkrs : VmxControl := ⟨entryControls, 22⟩
def loadGuestSpecCtrl : VmxControl := ⟨entryControls, 24⟩
def loadHostCet : VmxControl := ⟨exitControls, 28⟩
def loadHostEfer : VmxControl := ⟨exitControls, 21⟩
def loadHostFred : VmxControl := ⟨secondaryExitControls, 1⟩
def loadHostPat : VmxControl := ⟨exitControls, 19⟩
def loadHostPerf : VmxControl := ⟨exitControls, 12⟩
def loadHostPkrs : VmxControl := ⟨exitControls, 29⟩
def loadHostSpecCtrl : VmxControl := ⟨secondaryExitControls, 2⟩
def loadiwkeyExiting : VmxControl := ⟨tertiaryControls, 0⟩
def loadLbrCtl : VmxControl := ⟨entryControls, 21⟩
def loadRtitCtl : VmxControl := ⟨entryControls, 18⟩
def loadUinv : VmxControl := ⟨entryControls, 19⟩
def modeBasedExecute : VmxControl := ⟨secondaryControls, 22⟩
def modelled : List VmxControl :=
def monitorExiting : VmxControl := ⟨primaryControls, 29⟩
def monitorTrap : VmxControl := ⟨primaryControls, 27⟩
def movDrExiting : VmxControl := ⟨primaryControls, 23⟩
def mwaitExiting : VmxControl := ⟨primaryControls, 10⟩
def nmiExiting : VmxControl := ⟨pinControls, 3⟩
def nmiWindow : VmxControl := ⟨primaryControls, 22⟩
def optionalRuns : List Run :=
def pagingVerification : VmxControl := ⟨tertiaryControls, 3⟩
def pagingWrite : VmxControl := ⟨tertiaryControls, 2⟩
def pasidTranslation : VmxControl := ⟨secondaryControls, 21⟩
def pauseExiting : VmxControl := ⟨primaryControls, 30⟩
def pauseLoopExiting : VmxControl := ⟨secondaryControls, 10⟩
def pebsPhysical : VmxControl := ⟨tertiaryControls, 12⟩
def pml : VmxControl := ⟨secondaryControls, 17⟩
def postedInterrupts : VmxControl := ⟨pinControls, 7⟩
def preemption : VmxControl := ⟨pinControls, 6⟩
def rdpmcExiting : VmxControl := ⟨primaryControls, 11⟩
def rdrandExiting : VmxControl := ⟨secondaryControls, 11⟩
def rdseedExiting : VmxControl := ⟨secondaryControls, 16⟩
def rdtscExiting : VmxControl := ⟨primaryControls, 12⟩
def reportBusyStack : VmxControl := ⟨secondaryExitControls, 3⟩
def Run.fields (x : Run) : List Nat := (List.range x.count).map (x.first + 2 * ·)
def saveDebug : VmxControl := ⟨exitControls, 2⟩
def saveEfer : VmxControl := ⟨exitControls, 20⟩
def saveFred : VmxControl := ⟨secondaryExitControls, 0⟩
def savePat : VmxControl := ⟨exitControls, 18⟩
def savePerf : VmxControl := ⟨exitControls, 30⟩
def saveTimer : VmxControl := ⟨exitControls, 22⟩
def seamTelemetry : VmxControl := ⟨entryControls, 25⟩
def seamWidth : VmxControl := ⟨tertiaryControls, 5⟩
def secondary : VmxControl := ⟨primaryControls, 31⟩
def secondaryExit : VmxControl := ⟨exitControls, 31⟩
def shadowing : VmxControl := ⟨secondaryControls, 14⟩
def subPageWrites : VmxControl := ⟨secondaryControls, 23⟩
def tableExiting : VmxControl := ⟨secondaryControls, 2⟩
def tertiary : VmxControl := ⟨primaryControls, 17⟩
def tprShadow : VmxControl := ⟨primaryControls, 21⟩
def tracePhysical : VmxControl := ⟨secondaryControls, 24⟩
def tscOffsetting : VmxControl := ⟨primaryControls, 3⟩
def tscScaling : VmxControl := ⟨secondaryControls, 25⟩
def unrestricted : VmxControl := ⟨secondaryControls, 7⟩
def useMsrBitmaps : VmxControl := ⟨primaryControls, 28⟩
def virtualNmis : VmxControl := ⟨pinControls, 5⟩
def virtualSpecCtrl : VmxControl := ⟨tertiaryControls, 7⟩
def wbinvdExiting : VmxControl := ⟨secondaryControls, 6⟩
def x2apicMode : VmxControl := ⟨secondaryControls, 4⟩
end Vmcs
end VmxControl
end X86
module
namespace Vmcs
namespace VmxControl
namespace X86
open Vmcs
public import X86.State.Vmcs
SDM 3C 27.6 to 27.8, 3D Appendix B. -/
structure Run where
structure VmxControl where
