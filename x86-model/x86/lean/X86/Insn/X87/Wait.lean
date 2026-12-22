







    (raise (.debug .singleStep))
    endDelayForX87
    lift (.exit .resume)
  endDelayForX87
  let r ← regs
  let start ← startRegs
  memoryBreakpoint
  persist fun r => { r with interruptShadow := .none }
  raise .x87Error
  stop (.waiting false)
  when r.x87.pending (if r.cr0.ne then raiseX87Error else maybe ferrFreeze)
  whenShownIf .errorSignalFree (start.systemFlags.tf && start.interruptShadow == .movSs)
  whenShownIf .x87ErrorEndsDelay ((← startRegs).interruptShadow != .none) do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Reporting a pending x87 exception. -/
/-- End the delay after STI or a load of SS. A trap that it held back may be taken. -/
/-- Report an x87 exception that an earlier instruction left pending. Without CR0.NE a signal from
/-- Wait before this instruction for an interrupt or an outside signal. -/
@[expose] public section
def endDelayForX87 : Sem Unit := do
def ferrFreeze : Sem Unit := do
def raiseX87Error : Sem Unit := do
def x87Wait : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
outside decides whether it is ignored. SDM 1 8.7.2, APM 1 6.8.6.3. -/
public import X86.Sem.Breakpoint
