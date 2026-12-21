-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Apic

/-! How the interrupt controller takes in, offers and ends interrupts. -/

@[expose] public section
namespace X86

def Countdown.hasDeadline : Countdown → Bool
  | .counting _ _ _ => false
  | .deadline time => time != 0#64

def Countdown.expires (now : Nat) : Countdown → Bool
  | .counting _ _ current => current == 1#32
  | .deadline time => time != 0#64 && time.toNat ≤ᵇ now

/-- One step of the timer's own clock, whose rate is not specified. -/
def Countdown.step (c : Countdown) (now : Nat) : Countdown :=
  match c with
  | .counting periodic initial current =>
    if current == 0#32 then c
    else .counting periodic initial (if periodic && c.expires now then initial else current - 1#32)
  | .deadline _ => if c.expires now then .deadline 0#64 else c

/-- The timer will not interrupt. -/
def Timer.silent (t : Timer) : Bool :=
  match t.countdown with
  | .counting _ _ current => t.masked || current == 0#32
  | .deadline time => t.masked || time == 0#64

namespace Apic

/-- The highest requested vector, if its class beats the one in service. -/
def deliverable (a : Apic) : Option (Bits 8) :=
  a.irr.highest.filter fun vector =>
    a.isr.highest.all fun busy => Bits.ult (priorityClass busy) (priorityClass vector)

def request (a : Apic) (vector : Bits 8) (trigger : Trigger) : Apic :=
  { a with irr := a.irr.setBit vector.toNat true
           tmr := a.tmr.setBit vector.toNat (trigger == .level)
           offered := (a.deliverable.map fun v => a.offered.setBit v.toNat true).getD a.offered }

/-- Vectors below 16 name a source; any other counts as source 0. -/
def requestNmi (a : Apic) (vector : Bits 8) : Apic :=
  let source := if legalVector vector then 0 else vector.toNat
  { a with nmiPending := true, nmiSources := a.nmiSources.setBit source true }

def note (a : Apic) (e : ApicError) : Apic := { a with newErrors := a.newErrors.setBit e.bit true }

/-- The first error since the error register was written raises an interrupt. An interrupt for a
later error is left to `Machine.Step.deviceInterrupt`. -/
def fail (a : Apic) (e : ApicError) : Apic :=
  let entry := a.lvt.get .error
  let noted := a.note e
  if entry.masked || a.newErrors != 0#8 then noted
  else if entry.mode == .nmi then noted.requestNmi entry.vector
  else if legalVector entry.vector then noted.request entry.vector .edge
  else noted.note .receivedIllegal

def admit (a : Apic) (vector : Bits 8) (trigger : Trigger) : Apic :=
  if legalVector vector then a.request vector trigger else a.fail .receivedIllegal
