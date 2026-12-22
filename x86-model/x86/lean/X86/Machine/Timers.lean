





    platform := s.platform.post (pulse.2.toList.map fun signal => (i, signal)) }
    processors := s.processors.set i { c with apic := pulse.1 }
  let c := s.processors.get i
  let pulse := c.apic.pulse c.regs (s.platform.time.get i) which
  { s with
  | .apic => (a.timerStep (r.timerTime time), a.timerSignal (r.timerTime time))
  | .preemption => (a.preemptionStep time, none)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How the timers of a processor change the machine. -/
/-- One step of a timer of processor `i`. -/
/-- The controller after one step of a timer, and what the timer signals. -/
@[expose] public section
def Apic.pulse (a : Apic) (r : Regs) (time : Nat) : TimerKind → Apic × Option ApicSignal
def Machine.timerStep (s : Machine n Mem) (i : Fin n) (which : TimerKind) : Machine n Mem :=
end X86
module
namespace X86
public import X86.Machine.Machine
variable {n : Nat} {Mem : Type}
