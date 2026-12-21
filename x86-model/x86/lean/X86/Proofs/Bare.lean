












    cases c.regs.virt.mode <;> simp +contextual
    isaWithin subset cpu r entry = (entry.run (cycleWithin subset)).run cpu r := if_pos h
    revert h
    simp [diverts, route, Route.unless, *]
    unfold Regs.runsPlainly Virt.isBare Virt.inGuest
    x86Isa cpu r .instruction = instructionCycle.run cpu r := if_pos h
  cases g : r.virt.gif <;> simp [diverts, route, Route.unless, *]
  cases o : r.virt.mode <;> rw [o] at h <;> cases h <;> cases g : r.virt.gif <;> cases x <;>
  rw [h]; rfl
  show when r.virt.inGuest _ env r = _
  simp [interruptFlag, h, Virt.initial]
  simp [takes, route, h, Virt.initial, Route.unless]
  split
  split <;> simp [h]
  split at h <;> cases h
  unfold leases
  unfold useLease
  unfold Virt.inGuest at h
  unfold Virt.isBare at h
  · refine if_neg ?_
  · rfl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! With virtual machines off, every hook for them is the identity. -/
@[expose] public section
end X86
module
namespace X86
open Sem
public import X86.Isa
theorem isaWithin_plain (h : r.runsPlainly = true) (subset cpu entry) :
theorem notifyHost_host (h : r.virt.inGuest = false) (x) : notifyHost x env r = .ret ((), r) := by
theorem Processor.leases_plain {c : Processor} (h : c.regs.runsPlainly = true) : c.leases = [] := by
theorem Processor.useLease_none {c : Processor} (h : c.leases = []) (e) : c.useLease e = none := by
theorem Regs.diverts_bare (h : r.virt.isBare = true) (a x) : r.diverts a x = false := by
theorem Regs.diverts_host (h : r.virt.inGuest = false) (a x) : r.diverts a x = false := by
theorem Regs.interruptFlag_off (h : r.virt = .initial) : r.interruptFlag = r.systemFlags.ie := by
theorem Regs.takes_off (h : r.virt = .initial) (a x) : r.takes a x = true := by
theorem x86Isa_plain (h : r.runsPlainly = true) (cpu) :
variable {r : Regs} {env : Env}
