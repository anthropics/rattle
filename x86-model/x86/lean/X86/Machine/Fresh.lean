





  /-- The last XRSTOR and the line that MONITOR watches may be remembered. -/
  consistent : c.regs.consistent
  guestTlb : c.guestTlb = .empty
  hidden : { c.regs.hidden with xrstorInfo := none, monitored := [] } = .initial
  inFlight : s.platform.inFlight = []
  mem : s.mem = .initial s.mem.contents
  notRunning : ∀ entry rest, c.status ≠ .running entry rest
  processors : ∀ i, (s.processors.get i).Fresh
  readAhead : c.readAhead = none
  shootdowns : s.platform.shootdowns = []
  timer : c.apic.timerPending = none
  tlb : c.tlb = []
  virt : c.regs.virt = .initial ∧ c.apic.preemptionTimer = .stopped
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A `Fresh` machine is between instructions with nothing buffered or cached. -/
/-- No instruction, store, message or shootdown is under way, nothing is cached and virtual machines
@[expose] public section
are off. Interrupts may be pending, a spurious one may come, and timers may run. -/
end X86
module
namespace X86
public import X86.Machine.Machine
structure Machine.Fresh (s : X86Machine n) : Prop where
structure Processor.Fresh (c : Processor) : Prop where
variable {n : Nat}
