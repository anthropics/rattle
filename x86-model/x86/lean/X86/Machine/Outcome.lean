-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Step

/-! Where a run has got to. `(x86 cfg).EndsIn s t .halted` says that some run from `s` reaches `t`,
where every processor has stopped, nothing under way can wake one, and no shootdown or processor's
store is pending. Even if devices then stay idle, accessed flags may be set, a store that a
device buffered may reach memory, and a processor may write memory that it leases or find it
changed. -/

@[expose] public section
namespace X86
variable {n : Nat}

inductive Outcome
  /-- A processor has not stopped or may wake, or its store or a shootdown is pending. A timer or a
  message on its way counts even if held off by its priority or an illegal vector. -/
  | running
  /-- Every processor has stopped, and only a device could wake one. -/
  | halted
  /-- As `halted`, and some processor stopped on a fault it could not deliver. -/
  | shutdown
  /-- Some processor has left what the model covers. -/
  | stuck (reason : Unmodelled)
  deriving DecidableEq

/-- An INIT, or an event for guest mode, can be taken. -/
def Processor.initOrDivertedReady (c : Processor) : Bool :=
  (c.regs.takes c.apic .init && c.apic.initPending) ||
    Arrival.all.any fun x => c.status.accepts (.diverted x) && c.regs.diverts c.apic x

/-- An NMI, INIT or event for guest mode can be taken. -/
def Processor.nmiOrInitReady (c : Processor) : Bool :=
  (c.regs.takesNmi c.apic && c.apic.nmiPending) || c.initOrDivertedReady

def Processor.interruptReady (c : Processor) : Bool :=
  c.regs.takesInterrupts c.apic && (c.apic.extIntPending.isSome || c.apic.raced ||
    c.apic.deliverable.any fun v => !c.regs.masks v)

/-- A wait may end at any time, so a waiting processor counts as running. -/
def Processor.outcome (c : Processor) : Outcome :=
  match c.status with
  | .running _ (.exit (.stuck reason)) => .stuck reason
  | .running _ _ | .ready | .stopped (.waiting _) => .running
  | .stopped .halted => if c.nmiOrInitReady || c.interruptReady then .running else .halted
  | .stopped .shutdown => if c.nmiOrInitReady then .running else .shutdown
