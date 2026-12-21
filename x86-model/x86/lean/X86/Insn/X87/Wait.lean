-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Breakpoint

/-! Reporting a pending x87 exception. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- End the delay after STI or a load of SS. A trap that it held back may be taken. -/
def endDelayForX87 : Sem Unit := do
  let start ← startRegs
  persist fun r => { r with interruptShadow := .none }
  whenShownIf .errorSignalFree (start.systemFlags.tf && start.interruptShadow == .movSs)
    (raise (.debug .singleStep))
  memoryBreakpoint
