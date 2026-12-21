




























    (x : κ) : Prop where
  .inKernel .empty (K.enter i u e)
  /-- Inside an instruction, with the registers that a fault restores. It is `delayed` once it
  /-- Others may write it. -/
  /-- The bytes stored by `KernelStep.copyOut`, which may write them again. -/
  /-- The bytes that others may have written. Only those under a loose pin count. -/
  admitted : admit j s.kernel = some x
  buffer : Buffer
  contested : Loc
  has met a fault of paging (`UserStep.pageFault`). -/
  held : List Pin
  kernel : κ
  loc : Loc
  loose : Bool
  mem : Memory Nat
  Memory.Serve h.cfg.profile s.mem (.thread i)
  next : j = s.threads.length
  s.mem.drained (.thread thread) && !(s.threads.get thread).isRunning
  status : Option I.Status
  threads : Threads I κ
  written : Loc
  { s with threads := s.threads.set i t }
  | .absent => true
  | .running _ _ _ => true
  | [], .succ i, t => .absent :: set [] i t
  | [], .zero, t => [t]
  | [], _ => .absent
  | _ :: rest, .succ i => get rest i
  | _ :: rest, .zero, t => t :: rest
  | _ => false
  | _ => false
  | absent
  | first :: rest, .succ i, t => first :: set rest i t
  | inKernel (pins : Pins) (rest : KernelProg I κ UserRegs)
  | none => .ready child
  | ready (u : UserRegs)
  | running (saved : Regs) (delayed : Bool) (rest : Prog Regs)
  | some free => .inKernel .empty (.ask (.block free) fun _ => .ret child)
  | t :: _, .zero => t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The state of a process and those of its descendants that are in the model. Each thread has its
/-- `status` is set when the last process ends. -/
/-- A pinned buffer, with the physical addresses it had when it was pinned. -/
/-- A thread is absent, between instructions, inside one, or in the kernel. -/
/-- Memory as thread `i` sees it. -/
/-- Past the end of the list, threads are absent. -/
/-- The list grows as needed. -/
/-- The space of the thread that sees this state. -/
/-- The state as thread `i` sees it. -/
/-- The thread is not inside an instruction, and its stores have reached memory. -/
/-- Thread `j` can start, which leaves the kernel in state `x`. It gets the next index. -/
/-- Threads by index. One that has ended keeps its place. -/
/-- To memory, a thread is a processor. -/
/-- What a thread in the kernel has pinned. -/
/-- What the kernel may use for that thread. -/
@[expose] public section
abbrev Thread.entering (K : Kernel I κ) (i : Nat) (u : UserRegs) (e : KernelEntry) : Thread I κ :=
abbrev Threads (I : Interface) (κ : Type) : Type := List (Thread I κ)
abbrev UserMachine.loc (x : Buffer) : Loc := x.loc (s.reach K)
abbrev UserMachine.memView (s : UserMachine I κ) (i : Nat) : Contents := s.mem.view (.thread i)
abbrev X86.Agent.thread (i : Nat) : Agent Nat := .processor i
def Pins.empty : Pins := ⟨[], [], []⟩
def Thread.born (child : UserRegs) : (hold : Option (κ → Bool)) → Thread I κ
def Thread.isAbsent : Thread I κ → Bool
def Thread.isRunning : Thread I κ → Bool
def Threads.get : Threads I κ → Nat → Thread I κ
def Threads.set : Threads I κ → Nat → Thread I κ → Threads I κ
def UserMachine.drained (s : UserMachine I κ) (thread : Nat) : Bool :=
def UserMachine.reach : AddressSpace := K.reach s.kernel
def UserMachine.seenBy (i : Nat) : UserMachine I κ := { s with kernel := K.viewOf i s.kernel }
def UserMachine.Serves (i : Nat) : MemEvent → Memory Nat → Prop :=
def UserMachine.setThread (s : UserMachine I κ) (i : Nat) (t : Thread I κ) : UserMachine I κ :=
def UserMachine.space : AddressSpace := K.space s.kernel
end X86.User
inductive Thread (I : Interface) (κ : Type)
module
namespace X86.User
own store buffer in the machine's memory. -/
public import X86.Machine.Memory
public import X86User.Machine.Entry
public import X86User.Machine.Kernel
structure Pin where
structure Pins where
structure UserMachine (I : Interface) (κ : Type) where
structure UserMachine.CanStart (s : UserMachine I κ) (admit : Nat → κ → Option κ) (j : Nat)
variable (h : UserConfig) (K : Kernel I κ) (s : UserMachine I κ)
variable {I : Interface} {κ : Type}
