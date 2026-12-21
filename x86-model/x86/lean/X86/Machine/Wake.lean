











      c.maskedPending
    !c.regs.masks v && c.apic.promises v
    (label t).loads (state t).mem i line ∧ t ≤ u ∧ u < now ∧
    (label u).remoteWrite (state u).mem (state (u + 1)).mem i ∧ a ∈ line ∧
    (state (u + 1)).mem.contents.get a ≠ (state u).mem.contents.get a
    j != i && after.nonTemporalCount (.processor j) == before.nonTemporalCount (.processor j)
    j == i && overlap bytes.loc line && m.avoids (.processor i) bytes.loc
    masked && c.regs.virt.gif && Regs.interruptFlag { c.regs with systemFlags.ie := true } &&
    Prop :=
  ((m.buffer.get a).filter (·.isWrite .nonTemporal)).length
  (a.enabled && vector != a.spuriousVector) || a.extIntPending == some vector
  c.apic.extIntPending.isSome || c.apic.deliverable.any fun v =>
  match c.status with
  | .memory (.processor j) =>
  | .processor j (.memory (.load bytes)) | .processor j (.speculative (.load bytes)) =>
  | .processor j (.memory (.rmw .lock _)) => j != i
  | .stopped (.waiting _) => true
  | .stopped (.waiting masked) =>
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  ∃ line t u a, (∀ v, t ≤ v → v ≤ now → ((state v).processors.get i).regs.monitored = line) ∧
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What is sure to end a wait: a real interrupt that is promised and that only IF holds back, or
/-- A locked update or a buffered store, not a non-temporal one, of a processor other than `i`
/-- An interrupt is requested that setting IF would let in. -/
/-- Fairness may demand the vector. The spurious vector, and what a disabled controller holds, may
/-- Processor `i` loads from `line`, and not from its buffer. -/
/-- Since its last MONITOR before `now`, processor `i` loaded from the line, and then another
/-- The processor still waits, though the interrupt it asked to be woken by is there. -/
@[expose] public section
a write to the monitored line. -/
def Apic.promises (a : Apic) (vector : Bits 8) : Bool :=
def Label.loads (m : Memory (Fin n)) (i : Fin n) (line : Loc) : Label n → Bool
def Label.remoteWrite (before after : Memory (Fin n)) (i : Fin n) : Label n → Bool
def Memory.nonTemporalCount (m : Memory (Fin n)) (a : Agent (Fin n)) : Nat :=
def MonitorTriggered (state : Nat → X86Machine n) (label : Nat → Label n) (i : Fin n) (now : Nat) :
def Processor.maskedPending (c : Processor) : Bool :=
def Processor.wakeDue (c : Processor) : Bool :=
def Status.isWaiting : Status → Bool
end X86
module
namespace X86
never come, but for an ExtINT. -/
processor changed it. Other writes may be missed, against SDM 3A 11.10.4 and APM 3 MWAIT. -/
public import X86.Machine.Outcome
reaches memory. -/
variable {n : Nat}
