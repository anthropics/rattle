





    x86Isa cpu r .instruction = instructionCycle.run cpu r := x86Isa_plain mode.runsPlainly cpu
  simp [Regs.runsPlainly, Regs.mutesBreakpoints, mode.notGuest, mode.ring3, mode.noBreakpoints]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! User code outside guests runs the plain instruction cycle. -/
@[expose] public section
end X86.User
module
namespace X86.User
public import X86.Proofs.Bare
public import X86User.Machine.UserConfig
theorem UserMode.cycle (mode : UserMode h r.system) (cpu) :
theorem UserMode.runsPlainly (mode : UserMode h r.system) : r.runsPlainly = true := by
variable {h : UserConfig} {r : Regs}
