













    { r with rip := saved.rip, interruptShadow := shadow, systemFlags.rf := saved.systemFlags.rf })
  ask (.persist fun saved =>
  commit
  commit
  if start == .none then pure .none else anyOf .none [start]
  let r ← regs
  let r ← regs
  let shadow ← unfinishedShadow
  let shadow ← unfinishedShadow
  let start := (← startRegs).interruptShadow
  let start ← startRegs
  let untouched := if r.stepsInstructions then stopsStepped else pure true
  modifyRegs fun r => { r with rip := start.rip, interruptShadow := shadow }
  persist fun r => { r with systemFlags.rf := true }
  restart
  stop (.waiting masked)
  stop .halted
  when (!r.trapDue) do when (← if r.trapPending then anyBool else untouched) m
  when ((← startRegs).systemFlags.rf || !(← shows .suspendKeepsRf)) setResumeFlag
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Instructions that stop, or finish in several rounds. -/
/-- `m` is skipped if a debug trap is due, and may be skipped if one is perhaps due. When
/-- Point the working registers at the same instruction again. -/
/-- Save all but RIP and RF, so a later fault restarts with the progress made. -/
/-- Set RF, also for a fault or exit that follows. -/
/-- Stop an instruction that is partly done, to run it again. RF is set (SDM 3B 20.3.1.1, APM 2
/-- The delay after STI or a load of SS may last until the next instruction is finished. -/
3.1.6), or on AMD may stay clear. -/
@[expose] public section
abbrev clearResumeFlag : Sem Unit := setSystemFlags fun f => { f with rf := false }
abbrev persistResumeFlag : Sem Unit :=
def commitProgress : Sem Unit := do
def halt : Sem Unit := do
def restart : Sem Unit := do
def setResumeFlag : Sem Unit := setSystemFlags fun f => { f with rf := true }
def suspendInstruction : Sem Unit := do
def unfinishedShadow : Sem InterruptShadow := do
def unlessTrapped (stopsStepped : Sem Bool) (m : Sem Unit) : Sem Unit := do
def wait (masked : Bool) : Sem Unit := do
end X86.Sem
module
namespace X86.Sem
public import X86.Sem.Registers
public import X86.State.Mode
stepping, `stopsStepped` decides. -/
