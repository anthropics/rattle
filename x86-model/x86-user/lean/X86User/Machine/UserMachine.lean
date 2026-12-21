-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory
public import X86User.Machine.Entry
public import X86User.Machine.Kernel

/-! The state of a process and those of its descendants that are in the model. Each thread has its
own store buffer in the machine's memory. -/

@[expose] public section

/-- To memory, a thread is a processor. -/
abbrev X86.Agent.thread (i : Nat) : Agent Nat := .processor i

namespace X86.User

/-- A pinned buffer, with the physical addresses it had when it was pinned. -/
structure Pin where
  buffer : Buffer
  loc : Loc
  /-- Others may write it. -/
  loose : Bool

/-- What a thread in the kernel has pinned. -/
structure Pins where
  held : List Pin
  /-- The bytes stored by `KernelStep.copyOut`, which may write them again. -/
  written : Loc
  /-- The bytes that others may have written. Only those under a loose pin count. -/
  contested : Loc

def Pins.empty : Pins := ⟨[], [], []⟩

/-- A thread is absent, between instructions, inside one, or in the kernel. -/
inductive Thread (I : Interface) (κ : Type)
  | absent
  | ready (u : UserRegs)
  /-- Inside an instruction, with the registers that a fault restores. It is `delayed` once it
  has met a fault of paging (`UserStep.pageFault`). -/
  | running (saved : Regs) (delayed : Bool) (rest : Prog Regs)
  | inKernel (pins : Pins) (rest : KernelProg I κ UserRegs)

/-- Threads by index. One that has ended keeps its place. -/
abbrev Threads (I : Interface) (κ : Type) : Type := List (Thread I κ)

/-- `status` is set when the last process ends. -/
structure UserMachine (I : Interface) (κ : Type) where
  threads : Threads I κ
  kernel : κ
  mem : Memory Nat
  status : Option I.Status

variable {I : Interface} {κ : Type}

/-- Past the end of the list, threads are absent. -/
def Threads.get : Threads I κ → Nat → Thread I κ
  | [], _ => .absent
