













    (raise (.generalProtection ⟨.none, true⟩))
    (when r.shadowActive (storeShadow (r.ssp - 8#64) r.rip)))
    commit
    maybe writeEoi
    process stopped
    process stopped
    stop s
    when (← regs).cr4.fred (maybe (persist fun r => { r with delivering := some .benign }))
    writeEoi
  (if adjust.bit 0 then adjust else r.gpr.get .rsp - adjust) &&& ~~~15#64
  asEvent collect
  asEvent enter
  beforeFault (watchingAccesses .debugTrapsInexact m) do
  else do
  else if ← anyBool then Delivery.run (.external vector)
  if (← ask .readApic).isr.highest == some vector then do
  implicitRmw loc f
  jump r.uintr.handler
  let adjust := r.uintr.stackAdjust
  let loc ← locateLinear r (r.uintr.upidAddr + offset) 8 ⟨.write, .implicit, .b64⟩
  let posted ← updateOwn 8#64 fun _ => 0#64
  let r ← regs
  let r ← regs
  let vector := (← regs).uintr.uinv
  let vector := r.uintr.uirr.toNat.log2
  let words := [r.gpr.get .rsp, r.rflags, r.rip, Bits.ofNat 64 vector]
  modifyRegs fun s => { s with interruptShadow := .none }
  moveStack (-32#64)
  notifyHost (.delivering (.external (← regs).uintr.uinv) (← regs).rip)
  notifyHost .userInterrupt
  setGpr .rsp (frameTop r)
  setSystemFlags fun f => { f with tf := false, rf := false }
  setTracker .waiting
  setUintr fun u => { u with uirr := u.uirr ||| posted }
  setUintr fun u => { u with uirr := u.uirr.setBit vector false, uif := false }
  unlessTrapped anyBool (stopAgain stopped)
  void (par (fillSlots false (stackSlot 64) (words.map fun w => pure (.value w)) (pure ()))
  void (updateOwn 0#64 (·.setBit 0 false))
  when (Segmentation.tagged r (frameTop r - 8#64)) (maybe (raise (.stackFault .zero)))
  when r.shadowActive (addSsp (-8#64))
  | none => pure ()
  | some s => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Receiving user interrupts. A notification moves the posted vectors from the descriptor to the
/-- A processor that had stopped stops again, as SDM 3A 9.5.2 says of HLT. -/
/-- A tagged stack pointer may be refused. -/
/-- Breakpoints watch the accesses. FRED may report a fault as nested; SDM 3A 8.3 is silent. -/
/-- Clear the mark that a notification is on its way, then take the posted vectors. -/
/-- The notification is normally in service at the APIC, and is ended there. SDM 3A 9.5.1 does not
/-- The top of the handler's frame, aligned down to 16. -/
@[expose] public section
cover spurious interrupts or those of an external controller, which never enter service. They are
def asEvent (m : Sem Unit) : Sem Unit :=
def collect : Sem Unit := do
def enter : Sem Unit := do
def frameTop (r : Regs) : Bits 64 :=
def notify (stopped : Option Stop) : Sem Unit := do
def process (stopped : Option Stop) : Sem Unit := do
def run : Sem Unit := do
def stopAgain : Option Stop → Sem Unit
def updateOwn (offset : Bits 64) (f : Bits 64 → Bits 64) : Sem (Bits 64) := do
delivered as usual, or processed with or without ending another interrupt. -/
end UserDelivery
end X86
module
namespace UserDelivery
namespace X86
open Sem
processor, and delivery hands the highest one to the handler. SDM 3A 9.4.2 and 9.5. -/
public import X86.Delivery.Delivery
public import X86.Sem.Progress
