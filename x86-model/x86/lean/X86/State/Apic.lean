-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Each processor has an interrupt controller (APIC). It collects interrupts from devices, other
processors and its own timer as a set of requested vectors. A vector's priority class is its top
four bits. Its registers are MSRs in x2APIC mode. In xAPIC mode they are device memory, which is
not modelled.
SDM 3A 13.5, 13.8 and 13.12, APM 2 16.4, 16.6 and 16.11. -/

@[expose] public section
namespace X86

/-- The sender of a `level` interrupt is told when software ends it. -/
inductive Trigger | edge | level
  deriving DecidableEq

inductive ApicSignal
  | fixed (vector : Bits 8) (trigger : Trigger)
  /-- From an external controller, past the priority rules. -/
  | extInt (vector : Bits 8)
  /-- The vector only tells sources apart. -/
  | nmi (vector : Bits 8)
  | init
  /-- Start running at this page. -/
  | sipi (page : Bits 8)
  /-- The timer's pending interrupt, if any, is requested. -/
  | timer
  /-- Asks an AMD guest to look at its virtual controller. APM 2 15.29.8.2. -/
  | doorbell
  deriving DecidableEq

/-- The signals that start a processor. -/
def ApicSignal.boots : ApicSignal → Bool
  | .init | .sipi _ => true
  | .fixed _ _ | .extInt _ | .nmi _ | .timer | .doorbell => false

inductive Destination
  | one (apicId : Bits 32)
  /-- A group of 16 processors, and a set of its members. -/
  | cluster (logical : Bits 32)
  | all
  | allBut (apicId : Bits 32)

/-- A cluster number above one member bit. -/
def logicalId (apicId : Bits 32) : Bits 32 := apicId.slice 4 16 ++ 1#16 <<< apicId.field 0 4

def Destination.includes (apicId : Bits 32) : Destination → Bool
  | .one i => i == apicId
  | .cluster d => d.slice 16 16 == apicId.slice 4 16 && d.bit (apicId.field 0 4)
  | .all => true
  | .allBut i => i != apicId

structure ApicMessage where
  signal : ApicSignal
  dest : Destination

inductive Countdown
  | counting (periodic : Bool) (initial current : Bits 32)
  | deadline (time : Bits 64)

structure Timer where
  countdown : Countdown
  vector : Bits 8
  masked : Bool

/-- Intel's timer that makes a guest exit, set by the processor's clock. SDM 3C 28.5.1. -/
inductive PreemptionTimer
  | stopped | expired
  | due (time : Nat)
  deriving DecidableEq

/-- The timers of a processor. Each takes its own steps. -/
inductive TimerKind
  | apic | preemption

/-- Sources of interrupts next to the processor. They act as devices. -/
inductive LvtSource
  | thermal | counters | lint0 | lint1 | error
  /-- Intel: hardware errors that were corrected. -/
  | cmci
  /-- AMD: further sources. -/
  | extended (n : Bits 3)
  deriving DecidableEq, Hashable

inductive DeliveryMode | fixed | lowest | smi | reserved | nmi | init | sipi | extInt
  deriving DecidableEq

/-- Bits 8 to 10 of a command or of the entry for a source. -/
def DeliveryMode.of {n : Nat} (x : Bits n) : DeliveryMode :=
  List.getD [fixed, lowest, smi, reserved, nmi, init, sipi, extInt] (x.field 8 3) reserved

def DeliveryMode.toBits : DeliveryMode → Bits 3
  | .fixed => 0#3
  | .lowest => 1#3
  | .smi => 2#3
  | .reserved => 3#3
  | .nmi => 4#3
  | .init => 5#3
  | .sipi => 6#3
  | .extInt => 7#3
