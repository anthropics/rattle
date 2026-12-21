





    (platform : Platform n) : X86Machine n :=
    apic := { Apic.idle with bsp := bootstrap, x2Mode := false }.afterInit, readAhead := none }
    mem := .initial contents
    platform := { platform with inFlight := [], shootdowns := [] } }
  let boot := Status.running (.accepted .init none) (Startup.begin.run cpu regs)
  let regs := { r.afterInit cpu with virt := .initial, hidden := .initial }
  { processors := .ofFn fun i => Processor.reset (cfg.cpu i) (i == boot) (regs i)
  { regs := regs, status := if bootstrap then boot else .stopped .waitForSipi, mmu := .empty
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A machine after reset, where one processor is already booting. -/
/-- `r` supplies the registers that INIT keeps. The APIC is in xAPIC mode, as Intel's is at
/-- INIT on every processor: `boot` starts at the reset address and the others wait for a startup
@[expose] public section
def Machine.reset (cfg : Config n) (boot : Fin n) (regs : Fin n → Regs) (contents : Contents)
def Processor.reset (cpu : CpuModel) (bootstrap : Bool) (r : Regs) : Processor :=
end X86
module
namespace X86
or if the reset address is not RAM, as on real boards. SDM 3A 11.4 and 12.1, APM 2 14.1. -/
power-on and AMD's once firmware has turned it on. SDM 3A 13.12.5.1, APM 2 16.10. -/
public import X86.Delivery.Startup
public import X86.Machine.Fresh
signal. `regs` gives what INIT keeps. The first fetch is stuck if CR0.CD is set, as at power-on,
variable {n : Nat}
