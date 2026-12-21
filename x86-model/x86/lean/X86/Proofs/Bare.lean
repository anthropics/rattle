-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Isa

/-! With virtual machines off, every hook for them is the identity. -/

@[expose] public section
namespace X86
open Sem
variable {r : Regs} {env : Env}

theorem Regs.diverts_bare (h : r.virt.isBare = true) (a x) : r.diverts a x = false := by
  unfold Virt.isBare at h
  split at h <;> cases h
  cases g : r.virt.gif <;> simp [diverts, route, Route.unless, *]

theorem Regs.diverts_host (h : r.virt.inGuest = false) (a x) : r.diverts a x = false := by
  unfold Virt.inGuest at h
  cases o : r.virt.mode <;> rw [o] at h <;> cases h <;> cases g : r.virt.gif <;> cases x <;>
    simp [diverts, route, Route.unless, *]

theorem Regs.takes_off (h : r.virt = .initial) (a x) : r.takes a x = true := by
  simp [takes, route, h, Virt.initial, Route.unless]

theorem Regs.interruptFlag_off (h : r.virt = .initial) : r.interruptFlag = r.systemFlags.ie := by
