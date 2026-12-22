




        persist (·.afterInit c)
        stop .waitForSipi
      when (← showsBare .initBeforeStep) do
    let a ← ask .readApic
    let c ← cpu
    when (a.initPending && (← regs).takes a .init) do
  | .debug .singleStep => do
  | _ => pure ()
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A single-step trap may give way to INIT. -/
/-- Drop a single-step trap and wait for the pending INIT, with registers already reset. -/
@[expose] public section
def yieldToInit : Exception → Sem Unit
end X86
module
namespace X86
open Sem
public import X86.Delivery.Startup
public import X86.Machine.Accept
