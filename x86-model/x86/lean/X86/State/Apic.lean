































    activeLow := x.bit 13, levelSensed := x.bit 15 }
    extIntPending := none, initPending := false, sipiVector := none, bsp := false
    lvt := Table.const .initial, newErrors := 0#8, esr := 0#8
    priorityRaced := false, priorityReset := false, priorityMoved := false, nmiSources := 0#16
    suppressEoiBroadcast := false, divider := 0#4, focusOff := false }
    timer := { countdown := .counting false 0#32 0#32, vector := 0#8, masked := true }
    timerEarly := 0#64, timerPending := none, preemptionTimer := .stopped, doorbell := false
    x2Mode := true, enabled := true, spuriousVector := 0xFF#8, subPriority := 0#4
  (activeLow levelSensed : Bool)
  (newErrors esr : Bits 8)
  (nmiPending initPending : Bool)
  (switches.splice 0 e.vector).splice 8 e.mode.toBits
  /-- A group of 16 processors, and a set of its members. -/
  /-- A hint for lowest-priority delivery; stored only. -/
  /-- A new priority masked the interrupt being signalled, or INIT dropped it. -/
  /-- A write through CR8 may still be on its way to the priority register. -/
  /-- After INIT this processor boots at once; the others wait for a startup signal. -/
  /-- AMD: further sources. -/
  /-- Asks an AMD guest to look at its virtual controller. APM 2 15.29.8.2. -/
  /-- Bit 8 of the spurious-vector register. -/
  /-- Devices are not told when a `level` interrupt ends. -/
  /-- From an external controller, past the priority rules. -/
  /-- How a pin is sensed; stored only. -/
  /-- How each local source interrupts. -/
  /-- How long before the written deadline the timer is due. -/
  /-- Intel: hardware errors that were corrected. -/
  /-- Last requested with a `level` trigger. -/
  /-- Next in line, whatever the task priority, when another request came. Serving a request
  /-- Start running at this page. -/
  /-- Taken by the processor and not yet ended by software. -/
  /-- The errors since the error register was last written, and those it shows. -/
  /-- The last startup signal since INIT arrived. -/
  /-- The low half of the priority register, which has no effect; CR8 is the high half. -/
  /-- The priority has not been written since INIT. -/
  /-- The sources seen since the last non-maskable interrupt was taken. SDM 3A 7.7.3. -/
  /-- The timer's pending interrupt, if any, is requested. -/
  /-- The timer's rate; stored only. -/
  /-- The vector of a timer interrupt on its way. -/
  /-- The vector only tells sources apart. -/
  /-- Waiting to be taken by the processor. -/
  bsp : Bool
  clears the set. -/
  countdown : Countdown
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq, Hashable
  dest : Destination
  divider : Bits 4
  doorbell : Bool
  enabled : Bool
  extIntPending : Option (Bits 8)
  focusOff : Bool
  if x == 0#256 then none else some (Bits.ofNat 8 x.toNat.log2)
  irr : VectorSet
  isr : VectorSet
  let switches := Bits.ofFlags 64 [(13, e.activeLow), (15, e.levelSensed), (16, e.masked)]
  List.getD [fixed, lowest, smi, reserved, nmi, init, sipi, extInt] (x.field 8 3) reserved
  lvt : Table LvtSource LvtEntry
  masked : Bool
  masked : Bool
  mode : DeliveryMode
  nmiSources : Bits 16
  offered : VectorSet
  preemptionTimer : PreemptionTimer
  priorityMoved : Bool
  priorityRaced : Bool
  priorityReset : Bool
  signal : ApicSignal
  sipiVector : Option (Bits 8)
  spuriousVector : Bits 8
  subPriority : Bits 4
  suppressEoiBroadcast : Bool
  timer : Timer
  timerEarly : Bits 64
  timerPending : Option (Bits 8)
  tmr : VectorSet
  vector : Bits 8
  vector : Bits 8
  x2Mode : Bool
  { irr := 0#256, isr := 0#256, tmr := 0#256, offered := 0#256, nmiPending := false
  { vector := 0#8, mode := .fixed, masked := true, activeLow := false, levelSensed := false }
  { vector := x.slice 0 8, mode := .of x, masked := x.bit 16
  | .all => true
  | .allBut i => i != apicId
  | .cluster d => d.slice 16 16 == apicId.slice 4 16 && d.bit (apicId.field 0 4)
  | .extInt => 7#3
  | .fixed => 0#3
  | .fixed _ _ | .extInt _ | .nmi _ | .timer | .doorbell => false
  | .init => 5#3
  | .init | .sipi _ => true
  | .lowest => 1#3
  | .lowestRefused => 4
  | .nmi => 4#3
  | .notAccepted => 2
  | .one i => i == apicId
  | .receivedIllegal => 6
  | .reserved => 3#3
  | .sentIllegal => 5
  | .sipi => 6#3
  | .smi => 2#3
  | all
  | allBut (apicId : Bits 32)
  | apic | preemption
  | cluster (logical : Bits 32)
  | cmci
  | counting (periodic : Bool) (initial current : Bits 32)
  | deadline (time : Bits 64)
  | doorbell
  | due (time : Nat)
  | extended (n : Bits 3)
  | extInt (vector : Bits 8)
  | fixed (vector : Bits 8) (trigger : Trigger)
  | init
  | nmi (vector : Bits 8)
  | one (apicId : Bits 32)
  | sipi (page : Bits 8)
  | stopped | expired
  | thermal | counters | lint0 | lint1 | error
  | timer
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Each processor has an interrupt controller (APIC). It collects interrupts from devices, other
/-- `offered`, `priorityRaced`, `priorityReset`, `priorityMoved` and `timerEarly` are not registers:
/-- A cluster number above one member bit. -/
/-- Bits 8 to 10 of a command or of the entry for a source. -/
/-- Enabled and in x2APIC mode, with nothing pending and the timer stopped. -/
/-- How a source interrupts. SDM 3A 13.5.1, APM 2 16.4. -/
/-- Intel's timer that makes a guest exit, set by the processor's clock. SDM 3C 28.5.1. -/
/-- Sources of interrupts next to the processor. They act as devices. -/
/-- The controller refuses the lowest class. -/
/-- The position in the error register. -/
/-- The sender of a `level` interrupt is told when software ends it. -/
/-- The signals that start a processor. -/
/-- The timers of a processor. Each takes its own steps. -/
@[expose] public section
abbrev VectorSet := Bits 256
def ApicError.bit : ApicError → Nat
def ApicSignal.boots : ApicSignal → Bool
def DeliveryMode.of {n : Nat} (x : Bits n) : DeliveryMode :=
def DeliveryMode.toBits : DeliveryMode → Bits 3
def Destination.includes (apicId : Bits 32) : Destination → Bool
def idle : Apic :=
def legalVector (vector : Bits 8) : Bool := priorityClass vector != 0#4
def logicalId (apicId : Bits 32) : Bits 32 := apicId.slice 4 16 ++ 1#16 <<< apicId.field 0 4
def LvtEntry.initial : LvtEntry :=
def LvtEntry.ofBits (x : Bits 64) : LvtEntry :=
def LvtEntry.toBits (e : LvtEntry) : Bits 64 :=
def priorityClass (vector : Bits 8) : Bits 4 := vector.slice 4 4
def VectorSet.highest (x : VectorSet) : Option (Bits 8) :=
end Apic
end X86
four bits. Its registers are MSRs in x2APIC mode. In xAPIC mode they are device memory, which is
inductive ApicError | notAccepted | lowestRefused | sentIllegal | receivedIllegal
inductive ApicSignal
inductive Countdown
inductive DeliveryMode | fixed | lowest | smi | reserved | nmi | init | sipi | extInt
inductive Destination
inductive LvtSource
inductive PreemptionTimer
inductive TimerKind
inductive Trigger | edge | level
module
namespace Apic
namespace X86
not modelled.
processors and its own timer as a set of requested vectors. A vector's priority class is its top
public import X86.Base.Bits
public import X86.Base.Table
SDM 3A 13.5, 13.8 and 13.12, APM 2 16.4, 16.6 and 16.11. -/
structure Apic where
structure ApicMessage where
structure LvtEntry where
structure Timer where
they record history that decides which outcomes are open. -/
