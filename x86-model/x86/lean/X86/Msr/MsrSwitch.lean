-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.PlatformMsr

/-! Bits of platform MSRs that take something away from programs. `CpuModel.cpuid` describes the
processor with none applied. SDM 1 21.1.5 and 4 Tables 2-2 and 2-20, APM 2 3.2.10. -/

@[expose] public section
namespace X86.Insn

/-- Applies when the bit has the given value. -/
structure MsrSwitch where
  reg : Nat
  bit : Nat
  value : Bool

namespace MsrSwitch

def noSpeedStep : MsrSwitch := ⟨IntelMsr.miscEnable, 16, false⟩
def noMonitor : MsrSwitch := ⟨IntelMsr.miscEnable, 18, false⟩
def fewLeaves : MsrSwitch := ⟨IntelMsr.miscEnable, 22, true⟩
def noExecuteOff : MsrSwitch := ⟨IntelMsr.miscEnable, 34, true⟩
def noTurbo : MsrSwitch := ⟨IntelMsr.miscEnable, 38, true⟩
def kernelOnlyMonitor : MsrSwitch := ⟨AmdMsr.hwcr, 10, false⟩
