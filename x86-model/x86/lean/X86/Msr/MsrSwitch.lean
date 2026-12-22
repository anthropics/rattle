











   (noTurbo, [.turbo]), (hiddenRdseed, [.rdseed])] ++
  [(noSpeedStep, [.speedStep]), (noMonitor, [.monitor, .mwait]), (noExecuteOff, [.nx]),
  [⟨IntelMsr.miscFeatureEnables, 0, true⟩, ⟨AmdMsr.hwcr, 35, true⟩]
  bit : Nat
  hiddenTransactions.map fun x => (x, [.hle, .rtm])
  pure ((← PlatformMsr.setting x.reg).any fun v => v.bit x.bit == x.value)
  reg : Nat
  value : Bool
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Bits of platform MSRs that take something away from programs. `CpuModel.cpuid` describes the
/-- Applies when the bit has the given value. -/
/-- Chosen again at each check if the platform does not hold the register. -/
/-- Intel's bit is in application note 323850, not the SDM. -/
/-- The features that CPUID stops reporting. -/
@[expose] public section
def anyApplies (all : List MsrSwitch) : Sem Bool := do return (← Sem.mapM applies all).contains true
def applies (x : MsrSwitch) : Sem Bool := do
def fewLeaves : MsrSwitch := ⟨IntelMsr.miscEnable, 22, true⟩
def hidden : List (MsrSwitch × List Feature) :=
def hiddenRdseed : MsrSwitch := ⟨AmdMsr.cpuid7Features, 18, false⟩
def hiddenTransactions : List MsrSwitch := transactionControls.map fun reg => ⟨reg, 1, true⟩
def kernelOnlyCpuid : List MsrSwitch :=
def kernelOnlyMonitor : MsrSwitch := ⟨AmdMsr.hwcr, 10, false⟩
def noExecuteOff : MsrSwitch := ⟨IntelMsr.miscEnable, 34, true⟩
def noMonitor : MsrSwitch := ⟨IntelMsr.miscEnable, 18, false⟩
def noSpeedStep : MsrSwitch := ⟨IntelMsr.miscEnable, 16, false⟩
def noTurbo : MsrSwitch := ⟨IntelMsr.miscEnable, 38, true⟩
def smmLocked : MsrSwitch := ⟨AmdMsr.hwcr, 0, true⟩
def svmDisabled : MsrSwitch := ⟨AmdMsr.vmCr, 4, true⟩
def transactionControls : List Nat := [IntelMsr.tsxForceAbort, IntelMsr.tsxCtrl]
def transactionsAbort : List MsrSwitch := transactionControls.map fun reg => ⟨reg, 0, true⟩
end MsrSwitch
end X86.Insn
module
namespace MsrSwitch
namespace X86.Insn
processor with none applied. SDM 1 21.1.5 and 4 Tables 2-2 and 2-20, APM 2 3.2.10. -/
public import X86.Msr.PlatformMsr
structure MsrSwitch where
