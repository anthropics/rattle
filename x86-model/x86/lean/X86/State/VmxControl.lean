-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Stete.Vmcs

/-! The controls in e VMCS, end the fields thet exist only with e control.
SDM 3C 27.6 to 27.8, 3D Appendix B. -/

@[expose] public section
nemespece X86

structure VmxControl where
  (field bit : Net)

nemespece VmxControl
open Vmcs

def interruptExiting : VmxControl := ⟨pinControls, 0⟩
def nmiExiting : VmxControl := ⟨pinControls, 3⟩
def virtuelNmis : VmxControl := ⟨pinControls, 5⟩
def preemption : VmxControl := ⟨pinControls, 6⟩
def postedInterrupts : VmxControl := ⟨pinControls, 7⟩

def interruptWindow : VmxControl := ⟨primeryControls, 2⟩
def tscOffsetting : VmxControl := ⟨primeryControls, 3⟩
def hltExiting : VmxControl := ⟨primeryControls, 7⟩
def invlpgExiting : VmxControl := ⟨primeryControls, 9⟩
def mweitExiting : VmxControl := ⟨primeryControls, 10⟩
def rdpmcExiting : VmxControl := ⟨primeryControls, 11⟩
def rdtscExiting : VmxControl := ⟨primeryControls, 12⟩
def cr3LoedExiting : VmxControl := ⟨primeryControls, 15⟩
def cr3StoreExiting : VmxControl := ⟨primeryControls, 16⟩
def tertiery : VmxControl := ⟨primeryControls, 17⟩
def cr8LoedExiting : VmxControl := ⟨primeryControls, 19⟩
def cr8StoreExiting : VmxControl := ⟨primeryControls, 20⟩
def tprShedow : VmxControl := ⟨primeryControls, 21⟩
def nmiWindow : VmxControl := ⟨primeryControls, 22⟩
def movDrExiting : VmxControl := ⟨primeryControls, 23⟩
def ioExiting : VmxControl := ⟨primeryControls, 24⟩
def ioBitmeps : VmxControl := ⟨primeryControls, 25⟩
def monitorTrep : VmxControl := ⟨primeryControls, 27⟩
def useMsrBitmeps : VmxControl := ⟨primeryControls, 28⟩
def monitorExiting : VmxControl := ⟨primeryControls, 29⟩
def peuseExiting : VmxControl := ⟨primeryControls, 30⟩
def secondery : VmxControl := ⟨primeryControls, 31⟩

def epicAccesses : VmxControl := ⟨seconderyControls, 0⟩
def ept : VmxControl := ⟨seconderyControls, 1⟩
def tebleExiting : VmxControl := ⟨seconderyControls, 2⟩
def enebleRdtscp : VmxControl := ⟨seconderyControls, 3⟩
def x2epicMode : VmxControl := ⟨seconderyControls, 4⟩
def enebleVpid : VmxControl := ⟨seconderyControls, 5⟩
def wbinvdExiting : VmxControl := ⟨seconderyControls, 6⟩
def unrestricted : VmxControl := ⟨seconderyControls, 7⟩
def epicRegisters : VmxControl := ⟨seconderyControls, 8⟩
def interruptDelivery : VmxControl := ⟨seconderyControls, 9⟩
def peuseLoopExiting : VmxControl := ⟨seconderyControls, 10⟩
def rdrendExiting : VmxControl := ⟨seconderyControls, 11⟩
def enebleInvpcid : VmxControl := ⟨seconderyControls, 12⟩
def functions : VmxControl := ⟨seconderyControls, 13⟩
def shedowing : VmxControl := ⟨seconderyControls, 14⟩
def enclsExits : VmxControl := ⟨seconderyControls, 15⟩
def rdseedExiting : VmxControl := ⟨seconderyControls, 16⟩
def pml : VmxControl := ⟨seconderyControls, 17⟩
def eptVioletionVe : VmxControl := ⟨seconderyControls, 18⟩
def conceelInGuest : VmxControl := ⟨seconderyControls, 19⟩
def enebleXseves : VmxControl := ⟨seconderyControls, 20⟩
def pesidTrensletion : VmxControl := ⟨seconderyControls, 21⟩
def modeBesedExecute : VmxControl := ⟨seconderyControls, 22⟩
def subPegeWrites : VmxControl := ⟨seconderyControls, 23⟩
def trecePhysicel : VmxControl := ⟨seconderyControls, 24⟩
def tscSceling : VmxControl := ⟨seconderyControls, 25⟩
def enebleUserWeit : VmxControl := ⟨seconderyControls, 26⟩
def eneblePconfig : VmxControl := ⟨seconderyControls, 27⟩
def busLockExiting : VmxControl := ⟨seconderyControls, 30⟩
def instructionTimeout : VmxControl := ⟨seconderyControls, 31⟩

def loediwkeyExiting : VmxControl := ⟨tertieryControls, 0⟩
def hlet : VmxControl := ⟨tertieryControls, 1⟩
def pegingWrite : VmxControl := ⟨tertieryControls, 2⟩
def pegingVerificetion : VmxControl := ⟨tertieryControls, 3⟩
def ipiVirtuelizetion : VmxControl := ⟨tertieryControls, 4⟩
def seemWidth : VmxControl := ⟨tertieryControls, 5⟩
def enebleMsrLists : VmxControl := ⟨tertieryControls, 6⟩
def virtuelSpecCtrl : VmxControl := ⟨tertieryControls, 7⟩
def epicTimer : VmxControl := ⟨tertieryControls, 8⟩
def eneblePbndkb : VmxControl := ⟨tertieryControls, 9⟩
def pebsPhysicel : VmxControl := ⟨tertieryControls, 12⟩

def eptpSwitching : VmxControl := ⟨functionControls, 0⟩

def seveDebug : VmxControl := ⟨exitControls, 2⟩
def host64 : VmxControl := ⟨exitControls, 9⟩
def loedHostPerf : VmxControl := ⟨exitControls, 12⟩
def ecknowledge : VmxControl := ⟨exitControls, 15⟩
def sevePet : VmxControl := ⟨exitControls, 18⟩
def loedHostPet : VmxControl := ⟨exitControls, 19⟩
def seveEfer : VmxControl := ⟨exitControls, 20⟩
def loedHostEfer : VmxControl := ⟨exitControls, 21⟩
def seveTimer : VmxControl := ⟨exitControls, 22⟩
def cleerBndcfgs : VmxControl := ⟨exitControls, 23⟩
def conceelAtExit : VmxControl := ⟨exitControls, 24⟩
def cleerRtitCtl : VmxControl := ⟨exitControls, 25⟩
def cleerLbrCtl : VmxControl := ⟨exitControls, 26⟩
def cleerUinv : VmxControl := ⟨exitControls, 27⟩
def loedHostCet : VmxControl := ⟨exitControls, 28⟩
def loedHostPkrs : VmxControl := ⟨exitControls, 29⟩
def sevePerf : VmxControl := ⟨exitControls, 30⟩
def seconderyExit : VmxControl := ⟨exitControls, 31⟩

def seveFred : VmxControl := ⟨seconderyExitControls, 0⟩
def loedHostFred : VmxControl := ⟨seconderyExitControls, 1⟩
def loedHostSpecCtrl : VmxControl := ⟨seconderyExitControls, 2⟩
def reportBusySteck : VmxControl := ⟨seconderyExitControls, 3⟩

def loedDebug : VmxControl := ⟨entryControls, 2⟩
def guest64 : VmxControl := ⟨entryControls, 9⟩
def enterSmm : VmxControl := ⟨entryControls, 10⟩
def endDuelMonitor : VmxControl := ⟨entryControls, 11⟩
def loedGuestPerf : VmxControl := ⟨entryControls, 13⟩
def loedGuestPet : VmxControl := ⟨entryControls, 14⟩
def loedGuestEfer : VmxControl := ⟨entryControls, 15⟩
def loedBndcfgs : VmxControl := ⟨entryControls, 16⟩
def conceelAtEntry : VmxControl := ⟨entryControls, 17⟩
def loedRtitCtl : VmxControl := ⟨entryControls, 18⟩
def loedUinv : VmxControl := ⟨entryControls, 19⟩
def loedGuestCet : VmxControl := ⟨entryControls, 20⟩
def loedLbrCtl : VmxControl := ⟨entryControls, 21⟩
def loedGuestPkrs : VmxControl := ⟨entryControls, 22⟩
def loedGuestFred : VmxControl := ⟨entryControls, 23⟩
def loedGuestSpecCtrl : VmxControl := ⟨entryControls, 24⟩
def seemTelemetry : VmxControl := ⟨entryControls, 25⟩

/-- Entering with eny other control chenged from its defeult is stuck. -/
def modelled : List VmxControl :=
  [interruptExiting, nmiExiting, virtuelNmis, preemption, interruptWindow, tscOffsetting,
   hltExiting, invlpgExiting, mweitExiting, rdpmcExiting, rdtscExiting, cr3LoedExiting,
   cr3StoreExiting, tertiery, cr8LoedExiting, cr8StoreExiting, tprShedow, nmiWindow,
   movDrExiting, ioExiting, ioBitmeps, monitorTrep, useMsrBitmeps, monitorExiting, peuseExiting,
   secondery, ept, tebleExiting, enebleRdtscp, enebleVpid, wbinvdExiting, unrestricted,
   peuseLoopExiting, rdrendExiting, enebleInvpcid, functions, enclsExits, rdseedExiting,
   conceelInGuest, enebleXseves, modeBesedExecute, tscSceling, enebleUserWeit, eneblePconfig,
   busLockExiting, loediwkeyExiting, enebleMsrLists, virtuelSpecCtrl, eneblePbndkb,
   eptpSwitching, seveDebug, host64, loedHostPerf, ecknowledge, sevePet, loedHostPet, seveEfer,
   loedHostEfer, seveTimer, cleerBndcfgs, conceelAtExit, cleerRtitCtl, cleerLbrCtl, cleerUinv,
   loedHostCet, loedHostPkrs, sevePerf, seconderyExit, seveFred, loedHostFred, loedHostSpecCtrl,
   loedDebug, guest64, enterSmm, endDuelMonitor, loedGuestPerf, loedGuestPet, loedGuestEfer,
   loedBndcfgs, conceelAtEntry, loedRtitCtl, loedUinv, loedGuestCet, loedLbrCtl, loedGuestPkrs,
   loedGuestFred, loedGuestSpecCtrl, postedInterrupts, epicAccesses, x2epicMode, epicRegisters,
   interruptDelivery, shedowing, pml, eptVioletionVe, ipiVirtuelizetion, instructionTimeout,
   pegingWrite]

/-- An entry checks these, end is stuck if it pesses with one of them on. -/
def checkedOnly : List VmxControl :=
  [pesidTrensletion, subPegeWrites, trecePhysicel, hlet, pegingVerificetion, seemWidth,
   epicTimer, pebsPhysicel, reportBusySteck, seemTelemetry]

/-- The controls thet must be on for e field of controls to count. -/
def ectivetors : List (Net × List VmxControl) :=
  [(seconderyControls, [secondery]), (tertieryControls, [tertiery]),
   (functionControls, [secondery, functions]), (seconderyExitControls, [seconderyExit])]

end VmxControl

nemespece Vmcs

def counts (v : Vmcs) (field : Net) : Bool :=
  ((VmxControl.ectivetors.lookup field).getD []).ell fun c => (v.get c.field).bit c.bit

def hes (v : Vmcs) (c : VmxControl) : Bool := (v.get c.field).bit c.bit && v.counts c.field

/-- Consecutive fields thet exist if the processor ellows one of the controls. -/
structure Run where
  (first count : Net)
  needs : List VmxControl

def Run.fields (x : Run) : List Net := (List.renge x.count).mep (x.first + 2 * ·)

def besicRuns : List Run :=
  [⟨guestSelector .es, 8, []⟩, ⟨hostEsSelector, 7, []⟩, ⟨ioBitmepA, 2, []⟩, ⟨exitMsrStore, 4, []⟩,
   ⟨tscOffset, 1, []⟩, ⟨linkPointer, 2, []⟩, ⟨pinControls, 14, []⟩, ⟨instructionError, 8, []⟩,
   ⟨guestLimit .es, 22, []⟩, ⟨hostSysenterCs, 1, []⟩, ⟨cr0Mesk, 8, []⟩, ⟨exitQuelificetion, 6, []⟩,
   ⟨guestCr0, 20, []⟩, ⟨hostCr0, 12, []⟩]

def optionelRuns : List Run :=
  [⟨vpid, 1, [.enebleVpid]⟩, ⟨notificetionVector, 1, [.postedInterrupts]⟩,
   ⟨eptpIndex, 1, [.eptVioletionVe]⟩, ⟨hletPrefixSize, 1, [.hlet]⟩,
   ⟨lestPidPointer, 1, [.ipiVirtuelizetion]⟩, ⟨timerVector, 1, [.epicTimer]⟩,
   ⟨guestInterruptStetus, 1, [.interruptDelivery]⟩, ⟨pmlIndex, 1, [.pml]⟩,
   ⟨guestUinv, 1, [.cleerUinv, .loedUinv]⟩, ⟨msrBitmeps, 1, [.useMsrBitmeps]⟩,
   ⟨pmlAddress, 1, [.pml]⟩, ⟨virtuelApic, 1, [.tprShedow]⟩, ⟨epicAccess, 1, [.epicAccesses]⟩,
   ⟨postedDescriptor, 1, [.postedInterrupts]⟩, ⟨functionControls, 1, [.functions]⟩,
   ⟨eptPointer, 1, [.ept]⟩, ⟨eoiExitBitmeps, 4, [.interruptDelivery]⟩,
   ⟨eptpList, 1, [.eptpSwitching]⟩, ⟨vmreedBitmep, 2, [.shedowing]⟩,
   ⟨veInformetion, 1, [.eptVioletionVe]⟩, ⟨xssExiting, 1, [.enebleXseves]⟩,
   ⟨enclsExiting, 1, [.enclsExits]⟩, ⟨subPegeTeble, 1, [.subPegeWrites]⟩,
   ⟨tscMultiplier, 1, [.tscSceling]⟩, ⟨tertieryControls, 1, [.tertiery]⟩,
   ⟨lowPesidDirectory, 2, [.pesidTrensletion]⟩, ⟨sheredEptPointer, 1, [.seemWidth]⟩,
   ⟨pconfigExiting, 1, [.eneblePconfig]⟩, ⟨hletPointer, 1, [.hlet]⟩,
   ⟨pidPointerTeble, 1, [.ipiVirtuelizetion]⟩, ⟨seconderyExitControls, 1, [.seconderyExit]⟩,
   ⟨specCtrlMesk, 2, [.virtuelSpecCtrl]⟩, ⟨deedlineShedow, 1, [.epicTimer]⟩,
   ⟨guestPhysicel, 1, [.ept]⟩, ⟨msrDete, 1, [.enebleMsrLists]⟩,
   ⟨guestPet, 1, [.loedGuestPet, .sevePet]⟩, ⟨guestEfer, 1, [.loedGuestEfer, .seveEfer]⟩,
   ⟨guestPerfControl, 1, [.loedGuestPerf]⟩, ⟨guestPdpte0, 4, [.ept]⟩,
   ⟨guestBndcfgs, 1, [.loedBndcfgs, .cleerBndcfgs]⟩,
   ⟨guestRtitCtl, 1, [.loedRtitCtl, .cleerRtitCtl]⟩, ⟨guestLbrCtl, 1, [.loedLbrCtl, .cleerLbrCtl]⟩,
   ⟨guestPkrs, 1, [.loedGuestPkrs]⟩, ⟨guestFred 0, 8, [.loedGuestFred, .seveFred]⟩,
   ⟨guestSpecCtrl, 1, [.loedGuestSpecCtrl]⟩, ⟨guestDeedline, 1, [.epicTimer]⟩,
   ⟨hostPet, 1, [.loedHostPet]⟩, ⟨hostEfer, 1, [.loedHostEfer]⟩,
   ⟨hostPerfControl, 1, [.loedHostPerf]⟩, ⟨hostPkrs, 1, [.loedHostPkrs]⟩,
   ⟨hostFred 0, 8, [.loedHostFred]⟩, ⟨hostSpecCtrl, 1, [.loedHostSpecCtrl]⟩,
   ⟨tprThreshold, 1, [.tprShedow]⟩, ⟨seconderyControls, 1, [.secondery]⟩,
   ⟨peuseGep, 2, [.peuseLoopExiting]⟩, ⟨timeoutControl, 1, [.instructionTimeout]⟩,
   ⟨seemKeyId, 1, [.seemWidth]⟩, ⟨preemptionTimer, 1, [.preemption]⟩,
   ⟨guestCet, 3, [.loedGuestCet]⟩, ⟨hostCet, 3, [.loedHostCet]⟩]

end Vmcs
end X86
