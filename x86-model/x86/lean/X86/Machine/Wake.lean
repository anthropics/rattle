-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Outcome

/-! What is sure to end a wait: a real interrupt that is promised and that only IF holds back, or
a write to the monitored line. -/

@[expose] public section
namespace X86
variable {n : Nat}

/-- Fairness may demand the vector. The spurious vector, and what a disabled controller holds, may
never come, but for an ExtINT. -/
def Apic.promises (a : Apic) (vector : Bits 8) : Bool :=
  (a.enabled && vector != a.spuriousVector) || a.extIntPending == some vector

/-- An interrupt is requested that setting IF would let in. -/
def Processor.maskedPending (c : Processor) : Bool :=
  c.apic.extIntPending.isSome || c.apic.deliverable.any fun v =>
    !c.regs.masks v && c.apic.promises v

/-- The processor still waits, though the interrupt it asked to be woken by is there. -/
def Processor.wakeDue (c : Processor) : Bool :=
  match c.status with
  | .stopped (.waiting masked) =>
    masked && c.regs.virt.gif && Regs.interruptFlag { c.regs with systemFlags.ie := true } &&
      c.maskedPending
  | _ => false

