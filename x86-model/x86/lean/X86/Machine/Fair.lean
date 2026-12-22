


















      ¬ ((state u).processors.get i).MostUrgentIs kind) ∨
      ∃ e, label u = .processor i e ∧ e.executes
    (((state u).processors.get i).status.atRest ∧
    ((state u).processors.get i).status.runnable = false ∨
    ((state u).processors.get i).Takes i kind (label u)
    c.regs.virt.inSvmGuest || (c.regs.interruptShadow == .none && c.maskedPending)
    true
    ¬ (i, m) ∈ (state u).platform.inFlight ∨ label u = .processor i (.receive m)
    ∃ u, t ≤ u ∧ ((state u).processors.get i).status.isWaiting = false
  (m.buffer.get a).filter fun e => !e.isWrite .nonTemporal
  (∃ e, c.MostUrgent e) ∧ ∀ e, c.MostUrgent e → kind e
  /-- A kind is taken if from some time on it is most urgent whenever the processor rests. -/
  /-- The oldest `ordered` entry leaves, or there is none. -/
  c.CanAccept e ∧ ∀ other, c.CanAccept other → e.rank ≤ other.rank
  c.status.accepts e ∧ c.promises e ∧ ∃ a, Accept .strict c.regs c.apic e a
  drains : ∀ a, Often fun u => (state (u + 1)).mem.ordered a = ((state u).mem.ordered a).drop 1
  executes : ∀ i, Often fun u =>
  interrupts : ∀ i kind, Often fun u =>
  receives : ∀ i m, Often fun u =>
  shootdowns : ∀ x, Often fun u => ¬ x ∈ (state u).platform.shootdowns ∨ label u = .shootdown x
  ticks : ∀ i, Often fun u => label u = .tick i
  timers : ∀ i which, Often fun u => label u = .timer i which
  wakesOnInterrupt : ∀ i, Often fun u => ((state u).processors.get i).wakeDue = false
  wakesOnStore : ∀ t i, MonitorTriggered state label i t →
  | .deliver (.external vector) => c.apic.promises vector
  | .deliver e => if e.isNmi then 4 else 6
  | .diverted .doorbell =>
  | .diverted .doorbell => 10
  | .diverted .init => 1
  | .diverted .interrupt => 7
  | .diverted .interrupt => c.regs.interruptShadow == .none && c.maskedPending
  | .diverted .nmi => 5
  | .diverted .nmi => c.regs.interruptShadow == .none
  | .diverted .owed => 9
  | .diverted .preemption => !c.regs.waitsDeeply
  | .diverted .preemption => 3
  | .diverted .virtualNmi => 8
  | .init | .ignoredInit => 0
  | .ready | .stopped _ | .running _ (.exit (.stuck _))
  | .running (.exception _) (.exit (.raise _)) => true
  | .running _ (.exit (.stuck _)) | .stopped _ => false
  | .running _ _ => false
  | .running _ _ | .ready => true
  | .sipi _ | .diverted .sipi => 2
  | .speculative _ | .evict | .receive _ => false
  | .tau | .memory _ | .platform _ _ | .commit _ _ | .raise _ | .interrupt _ | .early _ =>
  | .user | .diverted .user => 11
  | _ => true
  ∃ e, kind e ∧ c.CanAccept e ∧ l = .processor i (.interrupt e)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Fair runs -/
/-! ## Which interrupt is owed -/
/-! ## Which processors owe a step -/
/-! Fairness is a premise on infinite runs; neither manual promises it. -/
/-- `e` can be taken now, and nothing more urgent can. -/
/-- `P` holds again and again. -/
/-- A promised interrupt can be taken now, under every profile. -/
/-- Between two computations, or with no promise of getting there: stuck, or faulting while it
/-- Fairness may demand that the event is taken. -/
/-- Processor `i`, in state `c`, takes an interrupt of this kind in its turn. -/
/-- Processors that can run do run; `ordered` stores, messages, shootdowns, clocks and timers
/-- Some interrupt is most urgent, and all that are so are of this kind. -/
/-- The buffer without its non-temporal stores, which may stay until something waits for them. -/
/-- The kinds of interrupt, most urgent first. Those that stay in a guest come after those that
@[expose] public section
advance; promised wake-ups and interrupts arrive. Stated for the machine states and labels of a
def Accepted.rank : Accepted → Nat
def Memory.ordered {π : Type} (m : Memory π) (a : Agent π) : List BufferEntry :=
def Often (P : Nat → Prop) : Prop := ∀ t, ∃ u, t ≤ u ∧ P u
def Processor.CanAccept (c : Processor) (e : Accepted) : Prop :=
def Processor.MostUrgent (c : Processor) (e : Accepted) : Prop :=
def Processor.MostUrgentIs (c : Processor) (kind : Accepted → Bool) : Prop :=
def Processor.promises (c : Processor) : Accepted → Bool
def Processor.Takes (c : Processor) (i : Fin n) (kind : Accepted → Bool) (l : Label n) : Prop :=
def ProcessorEvent.executes : ProcessorEvent → Bool
def Status.atRest : Status → Bool
def Status.runnable : Status → Bool
delivers a fault. -/
end X86
event pending, so it has a rank of its own. SDM 3A 7.9 and 9.4.2, 3C 28.2, APM 2 8.5. -/
its host may wait for, and a notification still precedes user interrupts. An exit may leave its
module
namespace X86
public import X86.Machine.Wake
run, which may be a run of a larger system. -/
structure Fair (state : Nat → X86Machine n) (label : Nat → Label n) : Prop where
variable {n : Nat}
