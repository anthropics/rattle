


































     .one platformInfo, .one coreCapabilities, .one archCapabilities, .one perfCapabilities]),
     .one pp1PowerLimit, hwp, .one pmCtl1, hwFeedback])]
     [.one mcuOptCtrl]),
     [.one memoryControl.toNat]),
     [.one pkgCstConfigControl]),
     [.one thermInterrupt, .one packageThermInterrupt]),
     lastBranchInfo, lbrInfo, .one lbrCtl, .one lbrDepth, lbrFromIp, lbrToIp])]
    counters c ++ branchRecords ++ tracing ++ errorLogs
   ((if freezes then enables else gauge) (counterBits c), [.one perfGlobalCtrl]),
   (6, .rrsbaCtrl), (7, .psfd), (8, .ddpdU), (10, .bhiCtrl)]
   (bufferless (if freezes then gauge causes else inert), [.one perfGlobalStatusSet]),
   (bufferless status, [.one perfGlobalStatus]),
   (command 1#64 1#64, [.one predCmd]),
   (control (Bits.zext 64 (c.cpuid 0x20 0).ebx) (bitsBelow 32), [.one hresetEnable])]
   (control (bitsBelow 2) (bitsBelow 2), [.one tsxCtrl]),
   (control (bitsBelow 4) (bitsBelow 4), [.one energyPerfBias]),
   (control (thresholds ||| bitsAt [0, 1, 2, 4]) everyBit,
   (control 1#64 1#64, [.one uarchMiscCtl])]
   (counterRule c 0, [aPmc]),
   (counterRule c 0x4000, [fixedCtr]),
   (enables (bitsAt fixedFields), [.one fixedCtrCtrl]),
   (eventSelect, [perfEvtSel]),
   (featureControlRule c, [.one featureControl]),
   (gauge (bitsBelow 16), [.one perfCtl]),
   (gauge (causes.setBit 63 true), [.one perfGlobalStatusReset]),
   (gauge 0#64, [.one thermStatus, .one packageThermStatus]),
   (gauge high32, [.one biosSignId])]
   (inert, [.one miscFeatureControl]),
   (inert, [.one pkgPowerLimit, .one dramPowerLimit, .one uncoreRatioLimit, .one pp0PowerLimit,
   (inert, [.one ppinCtl]),
   (inert, [pebsSettings, rtitOutput, .one rtitStatus, .one rtitCr3Match, rtitAddr, .one dsArea])]
   (inert, [pmcGpFx, offcoreRsp, .one perfMetrics])]
   (inertUnless (bitsAt [63]), pmcGpFx.each 4 3),
   (inertUnless 1#64, [.one bndcfgs]),
   (inertUnless 1#64, [.one rtitCtl]),
   (miscEnableRule c r, [.one miscEnable]),
   (partlyKnown 0#64 1#64, [.one miscFeatureEnables]),
   (status, [.one perfStatus, .one powerCtl]),
   (status, [.one temperatureTarget])]
   ({ control 0#64 (bitsBelow 3) with unmodelled := bitsAt [2] }, [.one tsxForceAbort]),
   ({ control 0#64 (bitsBelow 8) with volatile := bitsAt [4], unmodelled := bitsAt [1] },
   ({ partlyKnown 0#64 harmless with access := .guarded, volatile := harmless },
  [(0, .ibrs), (1, .stibp), (2, .ssbd), (3, .ipredCtrl), (4, .ipredCtrl), (5, .rrsbaCtrl),
  [(constant, [.one platformId, .one barrier, .one smmMonitorCtl, .one xapicDisableStatus,
  [(control (bitsBelow 32 &&& ~~~bitsAt [1]) everyBit, [.one umwaitControl]),
  [(control (c.bitsFor specCtrlBits) (bitsAt (specCtrlBits.map (·.1))), [.one specCtrl]),
  [(gauge everyBit, [pmc]),
  [(inert, [.one lbrSelect, .one lastBranchTos, .one lerInfo, lastBranchFromIp, lastBranchToIp,
  [(inertUnless everyBit, [.one pebsEnable]),
  [({ control (bitsAt [4]) everyBit with volatile := bitsAt [4] }, [.one clockModulation]),
  [({ partlyKnown 0#64 (bitsAt [splitLockDisable]) with access := .clearable },
  capabilities ++ switches c.asReported r ++ speculation c.asReported ++ power ++ thermal ++
  else kind == 0x4000 && (i <ᵇ leaf.edx.field 0 5 || (leaf.ecx ||| more.ebx).bit i)
  if kind == 0 then i <ᵇ leaf.eax.field 8 8 || more.eax.bit i
  let bufferless := fun (rule : MsrRule) => { rule with unmodelled := bitsAt [55, 62] }
  let causes := counterBits c ||| Bits.ofFlags 64 [(58, freezes), (59, freezes), (62, true)]
  let defined := bitsAt [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20]
  let fixed := c.counterLeaf.edx.field 0 5
  let fixedFields := (List.range (min fixed 4)).flatMap fun i => [4 * i, 4 * i + 1, 4 * i + 3]
  let freezes := 3 <ᵇ c.counterVersion
  let harmless := ~~~bitsAt [10, 31]
  let leaf := c.counterLeaf
  let listed := fun kind count => bitsAt ((List.range count).filter (c.listsIntelCounter kind))
  let more := c.cpuid 0x23 1
  let offered := (c.bitsFor [(2, .vmx), (18, .sgxPresent)]).setBit 1 (c.has .vmx && c.has .smx)
  let optional := (bitsAt [7, 11, 12, 18, 22, 23]).setBit 34 (!r.efer.nxe)
  let shared := c.bitsFor [(3, .thermalMonitor), (16, .speedStep), (23, .xtpr), (38, .turbo)]
  let thresholds := bitsBelow 16 <<< 8
  let width := if kind == 0 then c.counterLeaf.eax.field 16 8 else c.counterLeaf.edx.field 5 8
  listed 0 32 ||| listed 0x4000 16 <<< 32
  { control (1#64 ||| offered) defined with access := .lockable }
  { gauge (bitsBelow width) with reserved := if c.hidesCounters then 0#64 else ~~~bitsBelow width }
  { partlyKnown (1#64 ||| shared ||| c.bitsFor [(18, .monitor)]) optional with volatile := shared }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Intel's platform MSRs, under the names of SDM 4 Tables 2-2 and 2-20. -/
/-- A hypervisor may hide counters, and a chip with two kinds of core may list only those that both
/-- Any processor of the package may change the `shared` bits. Bit 34 turns no-execute off. -/
/-- Before version 4 a freeze clears the global control.
/-- Bits above the width are reserved, unless counters may be hidden. SDM 2 RDPMC, 3B 22.2.8. -/
/-- Counters may be hidden by a hypervisor that CPUID does not report. -/
/-- CPUID reloads the microcode revision in BIOS_SIGN_ID. -/
/-- Firmware enabled enclaves (bit 18) and locked the choice (bit 0). SDM 3D 37.7.1. -/
/-- Kind 0 is the general counters and kind 4000H the fixed ones. SDM 2 RDPMC. -/
/-- One bit for each listed counter, with the fixed ones from bit 32. -/
/-- Storing samples or traces in memory is not modelled. -/
/-- The bits that override forced aborts of transactions are not modelled. -/
/-- The bits that turn some port reads into MWAIT, or give it a timer, are not modelled. -/
/-- The model-specific stack and the architectural one. -/
/-- The version, and the number and width of the general and fixed counters. -/
@[expose] public section
Bit 63 of a counter's fourth register (CFG_C) stores samples in memory. Status bits 55 and 62
def aPmc : MsrRange := ⟨0x4C1, 0x4CA⟩
def archCapabilities : Nat := 0x10A
def barrier : Nat := 0x2F
def biosSignId : Nat := 0x8B
def biosUpdateTrigger : Nat := 0x79
def bndcfgs : Nat := 0xD90
def branchRecords : MsrTable :=
def capabilities : MsrTable :=
def clockModulation : Nat := 0x19A
def coreCapabilities : Nat := 0xCF
def counterBits (c : CpuModel) : Bits 64 :=
def counterRule (c : CpuModel) (kind : Nat) : MsrRule :=
def counters (c : CpuModel) : MsrTable :=
def CpuModel.counterLeaf (c : CpuModel) : CpuidResult := c.cpuid 0xA 0
def CpuModel.counterVersion (c : CpuModel) : Nat := c.counterLeaf.eax.field 0 8
def CpuModel.hidesCounters (c : CpuModel) : Bool := c.has .hypervisor || c.has .hybrid
def CpuModel.listsIntelCounter (c : CpuModel) (kind i : Nat) : Bool :=
def dramPowerLimit : Nat := 0x618
def dsArea : Nat := 0x600
def enablesEnclaves (v : Bits 64) : Bool := v.bit 0 && v.bit 18
def energyPerfBias : Nat := 0x1B0
def errorLogs : MsrTable := [(inert, [mcCtl2, .one mcgExtCtl])]
def featureControl : Nat := 0x3A
def featureControlRule (c : CpuModel) : MsrRule :=
def fixedCtr : MsrRange := ⟨0x309, 0x30F⟩
def fixedCtrCtrl : Nat := 0x38D
def hresetEnable : Nat := 0x17DA
def hwFeedback : MsrRange := ⟨0x17D0, 0x17D4⟩
def hwp : MsrRange := ⟨0x770, 0x777⟩
def lastBranchFromIp : MsrRange := ⟨0x680, 0x69F⟩
def lastBranchInfo : MsrRange := ⟨0xDC0, 0xDDF⟩
def lastBranchToIp : MsrRange := ⟨0x6C0, 0x6DF⟩
def lastBranchTos : Nat := 0x1C9
def lbrCtl : Nat := 0x14CE
def lbrDepth : Nat := 0x14CF
def lbrFromIp : MsrRange := ⟨0x1500, 0x151F⟩
def lbrInfo : MsrRange := ⟨0x1200, 0x121F⟩
def lbrSelect : Nat := 0x1C8
def lbrToIp : MsrRange := ⟨0x1600, 0x161F⟩
def lerInfo : Nat := 0x1E0
def mcCtl2 : MsrRange := ⟨0x280, 0x29F⟩
def mcgExtCtl : Nat := 0x4D0
def mcuOptCtrl : Nat := 0x123
def miscEnable : Nat := 0x1A0
def miscEnableRule (c : CpuModel) (r : Regs) : MsrRule :=
def miscFeatureControl : Nat := 0x1A4
def miscFeatureEnables : Nat := 0x140
def offcoreRsp : MsrRange := ⟨0x1A6, 0x1A7⟩
def packageThermInterrupt : Nat := 0x1B2
def packageThermStatus : Nat := 0x1B1
def pebsEnable : Nat := 0x3F1
def pebsSettings : MsrRange := ⟨0x3F2, 0x3F7⟩
def perfCapabilities : Nat := 0x345
def perfCtl : Nat := 0x199
def perfEvtSel : MsrRange := ⟨0x186, 0x18F⟩
def perfGlobalCtrl : Nat := 0x38F
def perfGlobalStatus : Nat := 0x38E
def perfGlobalStatusReset : Nat := 0x390
def perfGlobalStatusSet : Nat := 0x391
def perfMetrics : Nat := 0x329
def perfStatus : Nat := 0x198
def pkgCstConfigControl : Nat := 0xE2
def pkgPowerLimit : Nat := 0x610
def platformId : Nat := 0x17
def platformInfo : Nat := 0xCE
def pmc : MsrRange := ⟨0xC1, 0xCA⟩
def pmcGpFx : MsrRange := ⟨0x1900, 0x19FF⟩
def pmCtl1 : Nat := 0xDB1
def power : MsrTable :=
def powerCtl : Nat := 0x1FC
def pp0PowerLimit : Nat := 0x638
def pp1PowerLimit : Nat := 0x640
def ppinCtl : Nat := 0x4E
def rtitAddr : MsrRange := ⟨0x580, 0x587⟩
def rtitCr3Match : Nat := 0x572
def rtitCtl : Nat := 0x570
def rtitOutput : MsrRange := ⟨0x560, 0x561⟩
def rtitStatus : Nat := 0x571
def smbase : Nat := 0x9E
def smmMonitorCtl : Nat := 0x9B
def specCtrlBits : List (Nat × Feature) :=
def speculation (c : CpuModel) : MsrTable :=
def switches (c : CpuModel) (r : Regs) : MsrTable :=
def table (c : CpuModel) (r : Regs) : MsrTable :=
def temperatureTarget : Nat := 0x1A2
def thermal : MsrTable :=
def thermInterrupt : Nat := 0x19B
def thermStatus : Nat := 0x19C
def tracing : MsrTable :=
def tsxCtrl : Nat := 0x122
def tsxForceAbort : Nat := 0x10F
def uarchMiscCtl : Nat := 0x1B01
def umwaitControl : Nat := 0xE1
def uncoreRatioLimit : Nat := 0x620
def xapicDisableStatus : Nat := 0xBD
end Insn
end IntelMsr
end X86
have. SDM 3B 22.2.9.2. -/
module
namespace Insn
namespace IntelMsr
namespace X86
open MsrRule
open Sem
public import X86.Msr.MsrRule
public import X86.Sem.BusLock
report full buffers of traces and samples. -/
