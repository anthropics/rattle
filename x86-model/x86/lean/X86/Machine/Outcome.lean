
















      (c.regs.takesInterrupts c.apic || c.regs.route c.apic.preemptionTimer .interrupt == .divert))
    (if s.quiescent then .halted else .running)
    (List.finRange n).all fun i => s.mem.drained (.processor i) && (s.processors.get i).ignoresTimer
    [.stopped, .expired].contains c.apic.preemptionTimer
    Arrival.all.any fun x => c.status.accepts (.diverted x) && c.regs.diverts c.apic x
    c.apic.deliverable.any fun v => !c.regs.masks v)
    c.apic.timerPending.all (fun vector => c.ignores (.fixed vector .edge)) &&
    if c.initOrDivertedReady || (c.regs.takes c.apic .sipi && c.apic.sipiVector.isSome)
    legalVector vector && !(c.status.accepts (.deliver (.external vector)) &&
    s.platform.shootdowns.isEmpty &&
    then .running else .halted
  (c.apic.timer.silent || c.ignores (.fixed c.apic.timer.vector .edge)) &&
  (c.regs.takes c.apic .init && c.apic.initPending) ||
  (c.regs.takesNmi c.apic && c.apic.nmiPending) || c.initOrDivertedReady
  (List.finRange n).foldr (fun i rest => (s.processors.get i).outcome.join rest)
  /-- A processor has not stopped or may wake, or its store or a shootdown is pending. A timer or a
  /-- As `halted`, and some processor stopped on a fault it could not deliver. -/
  /-- Every processor has stopped, and only a device could wake one. -/
  /-- Some processor has left what the model covers. -/
  c.regs.takesInterrupts c.apic && (c.apic.extIntPending.isSome || c.apic.raced ||
  deriving DecidableEq
  match c.status with
  message on its way counts even if held off by its priority or an illegal vector. -/
  S.Always s Machine.NotStuck
  s.platform.inFlight.all (fun x => (s.processors.get x.1).ignores x.2) &&
  S.Reachable s t ∧ t.outcome = o
  | .fixed vector _ =>
  | .halted, .halted => .halted
  | .running _ (.exit (.stuck reason)) => .stuck reason
  | .running _ _ | .ready | .stopped (.waiting _) => .running
  | .running, _ | _, .running => .running
  | .shutdown, _ | _, .shutdown => .shutdown
  | .stopped .halted => if c.nmiOrInitReady || c.interruptReady then .running else .halted
  | .stopped .shutdown => if c.nmiOrInitReady then .running else .shutdown
  | .stopped .waitForSipi =>
  | .stuck reason, _ | _, .stuck reason => .stuck reason
  | .timer => true
  | _ => false
  | halted
  | running
  | shutdown
  | stuck (reason : Unmodelled)
  ∀ i reason, (s.processors.get i).outcome ≠ .stuck reason
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Where a run has got to. `(x86 cfg).EndsIn s t .halted` says that some run from `s` reaches `t`,
/-- A wait may end at any time, so a waiting processor counts as running. -/
/-- An INIT, or an event for guest mode, can be taken. -/
/-- An NMI, INIT or event for guest mode can be taken. -/
/-- Messages and timers are ignored, and no shootdown or processor's store is pending. -/
/-- No processor is stuck. -/
/-- The machine never leaves what the model covers. It may still shut down. -/
/-- The outcome of two parts of a machine together. -/
/-- The signal would not wake a stopped processor. The error for an illegal vector might.
@[expose] public section
`ignoresTimer` covers what an expiry requests. -/
changed. -/
def Lts.Defined {L Mem : Type} (S : Lts L (Machine n Mem)) (s : Machine n Mem) : Prop :=
def Lts.EndsIn {L : Type} (S : Lts L (X86Machine n)) (s t : X86Machine n) (o : Outcome) : Prop :=
def Machine.NotStuck {Mem : Type} (s : Machine n Mem) : Prop :=
def Machine.outcome (s : X86Machine n) : Outcome :=
def Machine.quiescent (s : X86Machine n) : Bool :=
def Outcome.join : Outcome → Outcome → Outcome
def Processor.ignores (c : Processor) : ApicSignal → Bool
def Processor.ignoresTimer (c : Processor) : Bool :=
def Processor.initOrDivertedReady (c : Processor) : Bool :=
def Processor.interruptReady (c : Processor) : Bool :=
def Processor.nmiOrInitReady (c : Processor) : Bool :=
def Processor.outcome (c : Processor) : Outcome :=
device buffered may reach memory, and a processor may write memory that it leases or find it
end X86
inductive Outcome
module
namespace X86
public import X86.Machine.Step
store is pending. Even if devices then stay idle, accessed flags may be set, a store that a
variable {n : Nat}
where every processor has stopped, nothing under way can wake one, and no shootdown or processor's
