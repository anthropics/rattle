


























           offered := (a.deliverable.map fun v => a.offered.setBit v.toNat true).getD a.offered }
           priorityRaced := a.priorityRaced && rest != 0#256 }
           tmr := a.tmr.setBit vector.toNat (trigger == .level)
    a.isr.highest.all fun busy => Bits.ult (priorityClass busy) (priorityClass vector)
    else .counting periodic initial (if periodic && c.expires now then initial else current - 1#32)
    enabled := false, nmiPending := a.nmiPending, sipiVector := a.sipiVector
    if current == 0#32 then c
    nmiSources := a.nmiSources, bsp := a.bsp, x2Mode := a.x2Mode
    priorityReset := true, priorityRaced := a.priorityRaced || a.deliverable.isSome }
    some .timer
  a.irr.highest.filter fun vector =>
  else b
  else if entry.mode == .nmi then noted.requestNmi entry.vector
  else if legalVector entry.vector then noted.request entry.vector .edge
  else none
  else noted.note .receivedIllegal
  if (a.timerSignal now).isSome then { b.admitTimer with timerPending := some a.timer.vector }
  if a.timer.countdown.expires now && !a.timer.masked && legalVector a.timer.vector then
  if entry.masked || a.newErrors != 0#8 then noted
  if legalVector vector then a.request vector trigger else a.fail .receivedIllegal
  let b := { a with timer.countdown := a.timer.countdown.step now }
  let entry := a.lvt.get .error
  let noted := a.note e
  let rest := a.irr.setBit vector.toNat false
  let source := if legalVector vector then 0 else vector.toNat
  match a.isr.highest with
  match a.timerPending with
  match c with
  match t.countdown with
  { a with irr := a.irr.setBit vector.toNat true
  { a with irr := rest, isr := a.isr.setBit vector.toNat true, offered := 0#256
  { a with nmiPending := true, nmiSources := a.nmiSources.setBit source true }
  { a with preemptionTimer := a.preemptionTimer.step time }
  { idle with
  | .counting _ _ _ => false
  | .counting _ _ current => current == 1#32
  | .counting _ _ current => t.masked || current == 0#32
  | .counting periodic initial current =>
  | .deadline _ => if c.expires now then .deadline 0#64 else c
  | .deadline time => t.masked || time == 0#64
  | .deadline time => time != 0#64
  | .deadline time => time != 0#64 && time.toNat ≤ᵇ now
  | .doorbell => { a with doorbell := true }
  | .due time => if time ≤ᵇ now then .expired else .due time
  | .extInt vector => { a with extIntPending := some vector }
  | .fixed vector trigger => if a.enabled then a.admit vector trigger else a
  | .init => { a with initPending := true, sipiVector := none }
  | .nmi vector => a.requestNmi vector
  | .sipi page => { a with sipiVector := some page }
  | .timer => a.admitTimer
  | none => a
  | none => a
  | p => p
  | some vector => admit { a with timerPending := none } vector .edge
  | some vector => { a with isr := a.isr.setBit vector.toNat false }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How the interrupt controller takes in, offers and ends interrupts. -/
/-- A disabled controller drops `fixed` interrupts. SDM 3B 25.27.1, APM 2 16.3.1. -/
/-- A pending NMI or startup signal stays. SDM 3A 13.4.7.3 and 13.12.5. -/
/-- After `priorityRaced` a spurious interrupt may come, unless the highest request waits for one in
/-- At most one timer interrupt is on its way: it has arrived once the next sets out. SDM 3A 13.5.1,
/-- One step of the timer's own clock, whose rate is not specified. -/
/-- The first error since the error register was written raises an interrupt. An interrupt for a
/-- The highest requested vector, if its class beats the one in service. -/
/-- The timer will not interrupt. -/
/-- Vectors below 16 name a source; any other counts as source 0. -/
/-- What the timer signals at its next step. The error interrupt for an illegal vector is left to
@[expose] public section
`Machine.Step.deviceInterrupt`. -/
APM 2 16.4. -/
def admit (a : Apic) (vector : Bits 8) (trigger : Trigger) : Apic :=
def admitTimer (a : Apic) : Apic :=
def afterInit (a : Apic) : Apic :=
def afterNmi (a : Apic) : Apic := { a with nmiPending := false, nmiSources := 0#16 }
def Apic.preemptionStep (a : Apic) (time : Nat) : Apic :=
def Countdown.expires (now : Nat) : Countdown → Bool
def Countdown.hasDeadline : Countdown → Bool
def Countdown.step (c : Countdown) (now : Nat) : Countdown :=
def deliverable (a : Apic) : Option (Bits 8) :=
def dispatch (a : Apic) (vector : Bits 8) : Apic :=
def eoi (a : Apic) : Apic :=
def fail (a : Apic) (e : ApicError) : Apic :=
def note (a : Apic) (e : ApicError) : Apic := { a with newErrors := a.newErrors.setBit e.bit true }
def PreemptionTimer.step (now : Nat) : PreemptionTimer → PreemptionTimer
def raced (a : Apic) : Bool := a.priorityRaced && (a.deliverable.isSome || a.irr == 0#256)
def receive (a : Apic) : ApicSignal → Apic
def request (a : Apic) (vector : Bits 8) (trigger : Trigger) : Apic :=
def requestNmi (a : Apic) (vector : Bits 8) : Apic :=
def Timer.silent (t : Timer) : Bool :=
def timerSignal (a : Apic) (now : Nat) : Option ApicSignal :=
def timerStep (a : Apic) (now : Nat) : Apic :=
end Apic
end X86
later error is left to `Machine.Step.deviceInterrupt`. -/
module
namespace Apic
namespace X86
public import X86.State.Apic
service. -/
