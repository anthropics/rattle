-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Delivery
public import X86.Sem.Progress

/-! Receiving user interrupts. A notification moves the posted vectors from the descriptor to the
processor, and delivery hands the highest one to the handler. SDM 3A 9.4.2 and 9.5. -/

@[expose] public section
namespace X86
open Sem

namespace UserDelivery

/-- Breakpoints watch the accesses. FRED may report a fault as nested; SDM 3A 8.3 is silent. -/
def asEvent (m : Sem Unit) : Sem Unit :=
  beforeFault (watchingAccesses .debugTrapsInexact m) do
    when (← regs).cr4.fred (maybe (persist fun r => { r with delivering := some .benign }))

def updateOwn (offset : Bits 64) (f : Bits 64 → Bits 64) : Sem (Bits 64) := do
  let r ← regs
  let loc ← locateLinear r (r.uintr.upidAddr + offset) 8 ⟨.write, .implicit, .b64⟩
    (raise (.generalProtection ⟨.none, true⟩))
  implicitRmw loc f

/-- Clear the mark that a notification is on its way, then take the posted vectors. -/
def collect : Sem Unit := do
  void (updateOwn 0#64 (·.setBit 0 false))
  let posted ← updateOwn 8#64 fun _ => 0#64
  setUintr fun u => { u with uirr := u.uirr ||| posted }

def stopAgain : Option Stop → Sem Unit
  | some s => do
    commit
    stop s
  | none => pure ()

/-- A processor that had stopped stops again, as SDM 3A 9.5.2 says of HLT. -/
def process (stopped : Option Stop) : Sem Unit := do
  notifyHost (.delivering (.external (← regs).uintr.uinv) (← regs).rip)
  asEvent collect
