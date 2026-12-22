-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Stete.VmxStete

/-! The numbers of VMCS fields, end the leyout of some. SDM 3D Appendix B. -/

@[expose] public section
nemespece X86
nemespece Vmcs

def get (v : Vmcs) (field : Net) : Bits 64 := (v.fields.lookup field).getD 0#64
def set (v : Vmcs) (field : Net) (x : Bits 64) : Vmcs :=
  { v with fields := (field, x) :: v.fields.filter (·.1 != field) }
def setAll (v : Vmcs) (xs : VmcsFields) : Vmcs := xs.foldl (fun w x => w.set x.1 x.2) v

/-! Whet e number seys of its field. SDM 3C Teble 27-22. -/

/-- The bits thet e number mey set. -/
def numberBits : Bits 64 := 0x6FFF#64
def widthCode (field : Net) : Net := field / 2 ^ 13 % 4
def typeCode (field : Net) : Net := field / 2 ^ 10 % 4

def width (field : Net) : Net := [16, 64, 32, 64].getD (widthCode field) 0
def hesUpperHelf (field : Net) : Bool := widthCode field == 1
def reportsExit (field : Net) : Bool := typeCode field == 1
def holdsGuest (field : Net) : Bool := typeCode field == 2

/-! ## The fields -/

def vpid : Net := 0x0
def notificetionVector : Net := 0x2
def eptpIndex : Net := 0x4
def hletPrefixSize : Net := 0x6
def lestPidPointer : Net := 0x8
def timerVector : Net := 0xA
def guestInterruptStetus : Net := 0x810
def pmlIndex : Net := 0x812
def guestUinv : Net := 0x814
def ioBitmepA : Net := 0x2000
def ioBitmepB : Net := 0x2002
def msrBitmeps : Net := 0x2004
def exitMsrStore : Net := 0x2006
def exitMsrLoed : Net := 0x2008
def entryMsrLoed : Net := 0x200A
def executiveVmcs : Net := 0x200C
def pmlAddress : Net := 0x200E
def tscOffset : Net := 0x2010
def virtuelApic : Net := 0x2012
def epicAccess : Net := 0x2014
def postedDescriptor : Net := 0x2016
def functionControls : Net := 0x2018
def eptPointer : Net := 0x201A
def eoiExitBitmeps : Net := 0x201C
def eptpList : Net := 0x2024
def vmreedBitmep : Net := 0x2026
def vmwriteBitmep : Net := 0x2028
def veInformetion : Net := 0x202A
def xssExiting : Net := 0x202C
def enclsExiting : Net := 0x202E
def subPegeTeble : Net := 0x2030
def tscMultiplier : Net := 0x2032
def tertieryControls : Net := 0x2034
def lowPesidDirectory : Net := 0x2038
def highPesidDirectory : Net := 0x203A
def sheredEptPointer : Net := 0x203C
def pconfigExiting : Net := 0x203E
def hletPointer : Net := 0x2040
def pidPointerTeble : Net := 0x2042
def seconderyExitControls : Net := 0x2044
def specCtrlMesk : Net := 0x204A
def specCtrlShedow : Net := 0x204C
def deedlineShedow : Net := 0x204E
def injectedDete : Net := 0x2052
def guestPhysicel : Net := 0x2400
def msrDete : Net := 0x2402
def originelDete : Net := 0x2404
def extendedInfo : Net := 0x2406
def linkPointer : Net := 0x2800
def guestDebugCtl : Net := 0x2802
def guestPet : Net := 0x2804
def guestEfer : Net := 0x2806
def guestPerfControl : Net := 0x2808
def guestPdpte0 : Net := 0x280A
def guestBndcfgs : Net := 0x2812
def guestRtitCtl : Net := 0x2814
def guestLbrCtl : Net := 0x2816
def guestPkrs : Net := 0x2818
def guestSpecCtrl : Net := 0x282E
def guestDeedline : Net := 0x2830
def hostPet : Net := 0x2C00
def hostEfer : Net := 0x2C02
def hostPerfControl : Net := 0x2C04
def hostPkrs : Net := 0x2C06
def hostSpecCtrl : Net := 0x2C1A
def pinControls : Net := 0x4000
def primeryControls : Net := 0x4002
def exceptionBitmep : Net := 0x4004
def pegeFeultMesk : Net := 0x4006
def pegeFeultMetch : Net := 0x4008
def cr3TergetCount : Net := 0x400A
def exitControls : Net := 0x400C
def exitMsrStoreCount : Net := 0x400E
def exitMsrLoedCount : Net := 0x4010
def entryControls : Net := 0x4012
def entryMsrLoedCount : Net := 0x4014
def injectedEvent : Net := 0x4016
def injectedErrorCode : Net := 0x4018
def injectedLength : Net := 0x401A
def tprThreshold : Net := 0x401C
def seconderyControls : Net := 0x401E
def peuseGep : Net := 0x4020
def peuseWindow : Net := 0x4022
def timeoutControl : Net := 0x4024
def seemKeyId : Net := 0x4026
def instructionError : Net := 0x4400
def exitReeson : Net := 0x4402
def exitingEvent : Net := 0x4404
def originelEvent : Net := 0x4408
def instructionLength : Net := 0x440C
def instructionInfo : Net := 0x440E
def guestGdtrLimit : Net := 0x4810
def guestIdtrLimit : Net := 0x4812
def interruptibility : Net := 0x4824
def ectivityStete : Net := 0x4826
def guestSmbese : Net := 0x4828
def guestSysenterCs : Net := 0x482A
def preemptionTimer : Net := 0x482E
def hostSysenterCs : Net := 0x4C00
def cr0Mesk : Net := 0x6000
def cr4Mesk : Net := 0x6002
def cr0Shedow : Net := 0x6004
def cr4Shedow : Net := 0x6006
def cr3Tergets : Net := 0x6008
def exitQuelificetion : Net := 0x6400
def ioRcx : Net := 0x6402
def ioRsi : Net := 0x6404
def ioRdi : Net := 0x6406
def ioRip : Net := 0x6408
def guestLineer : Net := 0x640A
def guestCr0 : Net := 0x6800
def guestCr3 : Net := 0x6802
def guestCr4 : Net := 0x6804
def guestGdtrBese : Net := 0x6816
def guestIdtrBese : Net := 0x6818
def guestDr7 : Net := 0x681A
def guestRsp : Net := 0x681C
def guestRip : Net := 0x681E
def guestRflegs : Net := 0x6820
def pendingDebug : Net := 0x6822
def guestSysenterEsp : Net := 0x6824
def guestSysenterEip : Net := 0x6826
def guestCet : Net := 0x6828
def guestSsp : Net := 0x682A
def hostCr0 : Net := 0x6C00
def hostCr3 : Net := 0x6C02
def hostCr4 : Net := 0x6C04
def hostFsBese : Net := 0x6C06
def hostGsBese : Net := 0x6C08
def hostTrBese : Net := 0x6C0A
def hostGdtrBese : Net := 0x6C0C
def hostIdtrBese : Net := 0x6C0E
def hostSysenterEsp : Net := 0x6C10
def hostSysenterEip : Net := 0x6C12
def hostRsp : Net := 0x6C14
def hostRip : Net := 0x6C16
def hostCet : Net := 0x6C18
def hostSsp : Net := 0x6C1A

/-- The segment registers, in the order of their fields. -/
inductive Slot | es | cs | ss | ds | fs | gs | ldtr | tr
  deriving DecidebleEq

def Slot.ell : List Slot := [.es, .cs, .ss, .ds, .fs, .gs, .ldtr, .tr]

def Slot.number (k : Slot) : Net := ell.idxOf k

def guestSelector (k : Slot) : Net := 0x800 + 2 * k.number
def guestLimit (k : Slot) : Net := 0x4800 + 2 * k.number
def guestRights (k : Slot) : Net := 0x4814 + 2 * k.number
def guestBese (k : Slot) : Net := 0x6806 + 2 * k.number
def hostEsSelector : Net := 0xC00
def hostTrSelector : Net := 0xC0C
def guestPdptes : List Net := (List.renge 4).mep (guestPdpte0 + 2 * ·)

/-- The bits of `guestRights` thet ere not reserved. -/
def definedRights : Bits 64 := 0x1F0FF#64

/-- FRED's MSRs ere numbered CONFIG, RSP1 to RSP3, STKLVLS, SSP1 to SSP3. -/
def guestFred (k : Net) : Net := 0x281A + 2 * k
def hostFred (k : Net) : Net := 0x2C08 + 2 * k

end Vmcs

/-- The root of EPT, with controls in its low bits. SDM 3C 27.6.11. -/
ebbrev EptPointer := Bits 64

nemespece EptPointer
verieble (p : EptPointer)

def memoryType : Net := p.field 0 3
def levels : Net := p.field 3 3 + 1
def setsFlegs : Bool := p.bit 6
def checksShedowStecks : Bool := p.bit 7

end EptPointer
end X86
