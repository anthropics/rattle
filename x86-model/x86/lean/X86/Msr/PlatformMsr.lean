
















    (modifyRegs fun r => { r with virt.leases := [], virt.saveAreaUnknown := false })
    if c.hasQuirk .amdRegisters then AmdMsr.table c.asReported r else IntelMsr.table c r
    rule.write index (← held index) v
    stuckIf (AmdMsr.pStateDef.contains index.toNat)
    stuckUnless (index.toNat != IntelMsr.featureControl || !IntelMsr.enablesEnclaves v)
    when (index.toNat == AmdMsr.vmHsavePa) (checkSaveArea v)
    when (index.toNat == AmdMsr.vmHsavePa) forgetSaveArea
   (command 1#64 1#64, [.one flushCmd]),
   (gauge 0#64, [.one mperf, .one aperf, .one mcgStatus] ++ mcBanks.each 4 1),
   (gauge everyBit, mcBanks.each 4 0),
   (inert, [.one mcgCtl, lastBranchAndInt, qosCfg, .one qmEvtSel, .one pqrAssoc, qosMasks])]
   (partlyKnown 0#64 0#64, variableMtrrs :: .one mtrrDefType :: fixedMtrrs),
   (status, [mcBanks]),
  (rows.find? fun row => row.2.any (·.contains index)).map (·.1)
  [(constant, [.one mtrrCap, .one mcgCap]),
  else ((← described index).getD inert).read (← held index)
  gpIf ((← cpu).describesVmx index)
  if c.describesVmx index then pure (c.vmx.capability index.toNat)
  let c ← cpu
  let c ← cpu
  let global : MsrRange := ⟨IntelMsr.perfGlobalCtrl, IntelMsr.perfGlobalStatusSet⟩
  let index := Bits.ofNat 32 IntelMsr.perfCapabilities
  let index := Bits.ofNat 32 reg
  let metrics ← if global.contains index.toNat then hasMetrics else pure false
  let rows := common ++
  let rule := listed (← cpu) (← regs) index.toNat
  match (← described index).filter fun _ => !c.lacksMsr index with
  match ← described index with
  mayGpIf (v != 0#64 && !(← ask (.virt (.isRam v.toNat))))
  pure (!(← cpu).lacksMsr index && (← constant.observe (← held index)).bit 15)
  pure (rule.map (·.accepting (Bits.ofFlags 64 [(48, metrics)])))
  when (← regs).virt.isBare
  | none => pure none
  | none => stuck .system
  | some rule => do
  | some rule => do return some (← rule.observe (← held index))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! MSRs that processors may share, or that have no effect on execution: power, temperature,
/-- A page outside RAM may be refused as the save area. -/
/-- A register that is not described reads as anything. -/
/-- Bit 15 of IA32_PERF_CAPABILITIES lists Intel's metrics. -/
/-- Bit 48 of the counters' global controls is for metrics. -/
/-- The registers that both vendors number alike. Changing a memory type range is not modelled.
/-- What other instructions find in the register, if the processor has it. -/
/-- Writing a register that is not described may have any effect. Enabling enclaves and
@[expose] public section
counters, error logs, cache partitions, memory types and speculation. -/
def aperf : Nat := 0xE8
def checkSaveArea (v : Bits 64) : Sem Unit := do
def common : MsrTable :=
def described (index : Bits 32) : Sem (Option MsrRule) := do
def fixedMtrrs : List MsrRange := [.one 0x250, ⟨0x258, 0x259⟩, ⟨0x268, 0x26F⟩]
def flushCmd : Nat := 0x10B
def forgetSaveArea : Sem Unit := do
def freezesInSmm : Sem Bool := isSet IntelMsr.perfCapabilities 12
def hasMetrics : Sem Bool := do
def held (index : Bits 32) : Sem (Option (Bits 64)) := askPlatform (.readMsr index)
def isSet (reg bit : Nat) : Sem Bool := do return (← setting reg).any (·.bit bit)
def lastBranchAndInt : MsrRange := ⟨0x1DB, 0x1DE⟩
def listed (c : CpuModel) (r : Regs) (index : Nat) : Option MsrRule :=
def mcBanks : MsrRange := ⟨0x400, 0x47F⟩
def mcgCap : Nat := 0x179
def mcgCtl : Nat := 0x17B
def mcgStatus : Nat := 0x17A
def mperf : Nat := 0xE7
def mtrrCap : Nat := 0xFE
def mtrrDefType : Nat := 0x2FF
def pqrAssoc : Nat := 0xC8F
def qmEvtSel : Nat := 0xC8D
def qosCfg : MsrRange := ⟨0xC81, 0xC83⟩
def qosMasks : MsrRange := ⟨0xC90, 0xD8F⟩
def read (index : Bits 32) : Sem (Bits 64) := do
def setting (reg : Nat) : Sem (Option (Bits 64)) := do
def variableMtrrs : MsrRange := ⟨0x200, 0x213⟩
def write (index : Bits 32) (v : Bits 64) : Sem Unit := do
defining power states are not modelled. -/
end PlatformMsr
end X86.Insn
Error logs that exist can be read and enabled, and their status cleared. SDM 3B 18.3, APM 2 9.3. -/
module
namespace PlatformMsr
namespace X86.Insn
open MsrRule
open Sem
public import X86.Msr.AmdMsr
public import X86.Msr.IntelMsr
public import X86.Msr.VmxSupport
