-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Fresh
public import X86.Delivery.Startup

/-! A machine after reset, where one processor is already booting. -/

@[expose] public section
namespace X86
variable {n : Nat}

/-- `r` supplies the registers that INIT keeps. The APIC is in xAPIC mode, as Intel's is at
power-on and AMD's once firmware has turned it on. SDM 3A 13.12.5.1, APM 2 16.10. -/
def Processor.reset (cpu : CpuModel) (bootstrap : Bool) (r : Regs) : Processor :=
