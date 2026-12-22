








  /-- A processor drops translations for INVLPGB. -/
  /-- A step of another part of a larger system. The machine itself never takes it. -/
  /-- A timer of processor `i` counts down or fires. -/
  /-- An internal step of the memory system, such as a store leaving a buffer. -/
  /-- The clock of a processor advances. -/
  fun s l t => S s l t ∧ l.closed interrupts
  | .device _ _ => false
  | .device d e => some (.device d, e.event)
  | .deviceInterrupt m => interrupts m
  | .memory _ | .deviceInterrupt _ | .tick _ | .timer _ _ | .shootdown _ | .silent => none
  | .processor _ _ | .memory _ | .tick _ | .timer _ _ | .shootdown _ | .silent => true
  | .processor i e => e.access.map fun x => (.processor i, x)
  | device (d : Nat) (e : DeviceAccess)
  | deviceInterrupt (m : ApicMessage)
  | memory (a : Agent (Fin n))
  | processor (i : Fin n) (e : ProcessorEvent)
  | shootdown (x : PendingShootdown n)
  | silent
  | tick (i : Fin n)
  | timer (i : Fin n) (which : TimerKind)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a step of the machine shows. -/
/-- The event memory serves in a step, walks and prefetches included. A store leaving a buffer is
/-- The system whose devices start no access and send only the messages in `interrupts`, whatever
@[expose] public section
A processor's counters, sensors, error reports and power feedback count as devices. -/
def Label.access : Label n → Option (Agent (Fin n) × MemEvent)
def Label.closed (interrupts : ApicMessage → Bool) : Label n → Bool
def Lts.closed (S : Lts (Label n) σ) (interrupts : ApicMessage → Bool) : Lts (Label n) σ :=
end X86
inductive Label (n : Nat)
module
namespace X86
not one, nor is a shootdown. -/
processors do with ports. Stores that devices buffered earlier may still land.
public import X86.Machine.Platform
variable {n : Nat} {σ : Type}
