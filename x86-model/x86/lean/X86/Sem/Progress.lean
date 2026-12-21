-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Registers
public import X86.State.Mode

/-! Instructions that stop, or finish in several rounds. -/

@[expose] public section
namespace X86.Sem

/-- The delay after STI or a load of SS may last until the next instruction is finished. -/
def unfinishedShadow : Sem InterruptShadow := do
  let start := (← startRegs).interruptShadow
  if start == .none then pure .none else anyOf .none [start]

/-- Save all but RIP and RF, so a later fault restarts with the progress made. -/
def commitProgress : Sem Unit := do
  let r ← regs
  let shadow ← unfinishedShadow
  ask (.persist fun saved =>
    { r with rip := saved.rip, interruptShadow := shadow, systemFlags.rf := saved.systemFlags.rf })

/-- Point the working registers at the same instruction again. -/
def restart : Sem Unit := do
  let start ← startRegs
  let shadow ← unfinishedShadow
  modifyRegs fun r => { r with rip := start.rip, interruptShadow := shadow }

