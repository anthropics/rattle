-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Vmcs

/-! The controls in a VMCS, and the fields that exist only with a control.
SDM 3C 27.6 to 27.8, 3D Appendix B. -/

@[expose] public section
namespace X86

structure VmxControl where
  (field bit : Nat)

namespace VmxControl
open Vmcs

def interruptExiting : VmxControl := ⟨pinControls, 0⟩
def nmiExiting : VmxControl := ⟨pinControls, 3⟩
def virtualNmis : VmxControl := ⟨pinControls, 5⟩
def preemption : VmxControl := ⟨pinControls, 6⟩
def postedInterrupts : VmxControl := ⟨pinControls, 7⟩

def interruptWindow : VmxControl := ⟨primaryControls, 2⟩
def tscOffsetting : VmxControl := ⟨primaryControls, 3⟩
def hltExiting : VmxControl := ⟨primaryControls, 7⟩
def invlpgExiting : VmxControl := ⟨primaryControls, 9⟩
def mwaitExiting : VmxControl := ⟨primaryControls, 10⟩
def rdpmcExiting : VmxControl := ⟨primaryControls, 11⟩
def rdtscExiting : VmxControl := ⟨primaryControls, 12⟩
def cr3LoadExiting : VmxControl := ⟨primaryControls, 15⟩
def cr3StoreExiting : VmxControl := ⟨primaryControls, 16⟩
def tertiary : VmxControl := ⟨primaryControls, 17⟩
def cr8LoadExiting : VmxControl := ⟨primaryControls, 19⟩
def cr8StoreExiting : VmxControl := ⟨primaryControls, 20⟩
def tprShadow : VmxControl := ⟨primaryControls, 21⟩
def nmiWindow : VmxControl := ⟨primaryControls, 22⟩
def movDrExiting : VmxControl := ⟨primaryControls, 23⟩
def ioExiting : VmxControl := ⟨primaryControls, 24⟩
def ioBitmaps : VmxControl := ⟨primaryControls, 25⟩
def monitorTrap : VmxControl := ⟨primaryControls, 27⟩
def useMsrBitmaps : VmxControl := ⟨primaryControls, 28⟩
def monitorExiting : VmxControl := ⟨primaryControls, 29⟩
def pauseExiting : VmxControl := ⟨primaryControls, 30⟩
def secondary : VmxControl := ⟨primaryControls, 31⟩

def apicAccesses : VmxControl := ⟨secondaryControls, 0⟩
def ept : VmxControl := ⟨secondaryControls, 1⟩
def tableExiting : VmxControl := ⟨secondaryControls, 2⟩
def enableRdtscp : VmxControl := ⟨secondaryControls, 3⟩
def x2apicMode : VmxControl := ⟨secondaryControls, 4⟩
def enableVpid : VmxControl := ⟨secondaryControls, 5⟩
def wbinvdExiting : VmxControl := ⟨secondaryControls, 6⟩
def unrestricted : VmxControl := ⟨secondaryControls, 7⟩
def apicRegisters : VmxControl := ⟨secondaryControls, 8⟩
def interruptDelivery : VmxControl := ⟨secondaryControls, 9⟩
def pauseLoopExiting : VmxControl := ⟨secondaryControls, 10⟩
def rdrandExiting : VmxControl := ⟨secondaryControls, 11⟩
def enableInvpcid : VmxControl := ⟨secondaryControls, 12⟩
def functions : VmxControl := ⟨secondaryControls, 13⟩
def shadowing : VmxControl := ⟨secondaryControls, 14⟩
def enclsExits : VmxControl := ⟨secondaryControls, 15⟩
def rdseedExiting : VmxControl := ⟨secondaryControls, 16⟩
def pml : VmxControl := ⟨secondaryControls, 17⟩
def eptViolationVe : VmxControl := ⟨secondaryControls, 18⟩
def concealInGuest : VmxControl := ⟨secondaryControls, 19⟩
def enableXsaves : VmxControl := ⟨secondaryControls, 20⟩
def pasidTranslation : VmxControl := ⟨secondaryControls, 21⟩
def modeBasedExecute : VmxControl := ⟨secondaryControls, 22⟩
def subPageWrites : VmxControl := ⟨secondaryControls, 23⟩
def tracePhysical : VmxControl := ⟨secondaryControls, 24⟩
def tscScaling : VmxControl := ⟨secondaryControls, 25⟩
def enableUserWait : VmxControl := ⟨secondaryControls, 26⟩
def enablePconfig : VmxControl := ⟨secondaryControls, 27⟩
def busLockExiting : VmxControl := ⟨secondaryControls, 30⟩
def instructionTimeout : VmxControl := ⟨secondaryControls, 31⟩

def loadiwkeyExiting : VmxControl := ⟨tertiaryControls, 0⟩
def hlat : VmxControl := ⟨tertiaryControls, 1⟩
def pagingWrite : VmxControl := ⟨tertiaryControls, 2⟩
def pagingVerification : VmxControl := ⟨tertiaryControls, 3⟩
def ipiVirtualization : VmxControl := ⟨tertiaryControls, 4⟩
def seamWidth : VmxControl := ⟨tertiaryControls, 5⟩
def enableMsrLists : VmxControl := ⟨tertiaryControls, 6⟩
def virtualSpecCtrl : VmxControl := ⟨tertiaryControls, 7⟩
def apicTimer : VmxControl := ⟨tertiaryControls, 8⟩
def enablePbndkb : VmxControl := ⟨tertiaryControls, 9⟩
def pebsPhysical : VmxControl := ⟨tertiaryControls, 12⟩

def eptpSwitching : VmxControl := ⟨functionControls, 0⟩

def saveDebug : VmxControl := ⟨exitControls, 2⟩
def host64 : VmxControl := ⟨exitControls, 9⟩
def loadHostPerf : VmxControl := ⟨exitControls, 12⟩
def acknowledge : VmxControl := ⟨exitControls, 15⟩
def savePat : VmxControl := ⟨exitControls, 18⟩
def loadHostPat : VmxControl := ⟨exitControls, 19⟩
def saveEfer : VmxControl := ⟨exitControls, 20⟩
def loadHostEfer : VmxControl := ⟨exitControls, 21⟩
def saveTimer : VmxControl := ⟨exitControls, 22⟩
def clearBndcfgs : VmxControl := ⟨exitControls, 23⟩
def concealAtExit : VmxControl := ⟨exitControls, 24⟩
def clearRtitCtl : VmxControl := ⟨exitControls, 25⟩
def clearLbrCtl : VmxControl := ⟨exitControls, 26⟩
def clearUinv : VmxControl := ⟨exitControls, 27⟩
def loadHostCet : VmxControl := ⟨exitControls, 28⟩
def loadHostPkrs : VmxControl := ⟨exitControls, 29⟩
def savePerf : VmxControl := ⟨exitControls, 30⟩
def secondaryExit : VmxControl := ⟨exitControls, 31⟩
