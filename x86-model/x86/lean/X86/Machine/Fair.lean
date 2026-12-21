-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Wake

/-! Fairness is a premise on infinite runs; neither manual promises it. -/

@[expose] public section
namespace X86
variable {n : Nat}

/-! ## Which processors owe a step -/

def ProcessorEvent.executes : ProcessorEvent → Bool
  | .speculative _ | .evict | .receive _ => false
  | .tau | .memory _ | .platform _ _ | .commit _ _ | .raise _ | .interrupt _ | .early _ =>
    true

def Status.runnable : Status → Bool
  | .running _ (.exit (.stuck _)) | .stopped _ => false
  | .running _ _ | .ready => true

/-- Between two computations, or with no promise of getting there: stuck, or faulting while it
delivers a fault. -/
def Status.atRest : Status → Bool
  | .ready | .stopped _ | .running _ (.exit (.stuck _))
  | .running (.exception _) (.exit (.raise _)) => true
  | .running _ _ => false

/-- The buffer without its non-temporal stores, which may stay until something waits for them. -/
def Memory.ordered {π : Type} (m : Memory π) (a : Agent π) : List BufferEntry :=
  (m.buffer.get a).filter fun e => !e.isWrite .nonTemporal

/-! ## Which interrupt is owed -/

/-- Fairness may demand that the event is taken. -/
def Processor.promises (c : Processor) : Accepted → Bool
  | .deliver (.external vector) => c.apic.promises vector
  | .diverted .interrupt => c.regs.interruptShadow == .none && c.maskedPending
  | .diverted .nmi => c.regs.interruptShadow == .none
  | .diverted .doorbell =>
    c.regs.virt.inSvmGuest || (c.regs.interruptShadow == .none && c.maskedPending)
  | .diverted .preemption => !c.regs.waitsDeeply
  | _ => true

/-- A promised interrupt can be taken now, under every profile. -/
def Processor.CanAccept (c : Processor) (e : Accepted) : Prop :=
  c.status.accepts e ∧ c.promises e ∧ ∃ a, Accept .strict c.regs c.apic e a

/-- The kinds of interrupt, most urgent first. Those that stay in a guest come after those that
its host may wait for, and a notification still precedes user interrupts. An exit may leave its
event pending, so it has a rank of its own. SDM 3A 7.9 and 9.4.2, 3C 28.2, APM 2 8.5. -/
def Accepted.rank : Accepted → Nat
