-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs
public import X86User.Machine.AddressSpace

/-! Kernel code denotes a tree of requests, as an instruction does: each request is one step, and
other threads run between steps. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ α β : Type}

/-- A new process, or a thread that starts in the kernel. -/
structure ForkChild (I : Interface) (κ : Type) where
  regs : UserRegs
  /-- It runs in the model. Otherwise it is part of the world. -/
  inModel : Bool
  /-- Frames below this are copied, each to the frame that is this far above it. -/
  copied : κ → Nat
  /-- The state with the child, given its thread and that distance. -/
  admit : (thread shift : Nat) → κ → Option κ
  /-- What the world is told, given the thread of a child in the model. -/
  notice : (thread : Option Nat) → κ → I.Notice

abbrev ForkChild.join (child : ForkChild I κ) (thread : Nat) (x : κ) : Option κ :=
  child.admit thread (child.copied x) x

/-- The requests of a kernel with state `κ`. -/
inductive KernelReq (I : Interface) (κ : Type)
  | choose (c : I.Choice)
  /-- The answer is the old state. -/
  | getModify (f : κ → κ)
  /-- Change the state by the frames in which the thread sees more than zeros. -/
  | scanNonzero (f : (used : Nat → Bool) → κ → κ)
  /-- Read a buffer. It is pinned until it is unpinned or the thread leaves the kernel. -/
  | pinRead (buffer : Buffer)
  /-- Pin a buffer without reading it. -/
  | pin (buffer : Buffer)
  /-- Pin data that others may write meanwhile, and read it if it is input. -/
  | pinLoose (buffer : Buffer)
  /-- Unpin what is not kept. -/
  | unpin (kept : Buffer → Bool)
  /-- Read a few bytes at once, with no pin, if they are within reach and no call may be filling
  them. The state comes with the answer. -/
  | peek (buffer : Buffer)
  /-- Load four bytes and change the state, in one step. -/
  | load (a : U64) (f : Bits 32 → κ → κ)
  /-- One atomic store. Pinned bytes may be stored in pieces instead (`KernelStep.copyOut`). -/
  | store (a : U64) (bytes : List Byte)
  /-- Change four bytes by a locked instruction, and the state. The answer has the old ones. -/
  | rmw (a : U64) (f : Bits 32 × κ → Bits 32 × κ)
  /-- Wait for the thread's stores to reach memory. -/
  | drain
  /-- Wait until another thread is outside an instruction and its stores have reached memory, as
  after interrupting it. -/
  | drainOther (thread : Nat)
  /-- Drain, then have these threads drop the code they fetched early from these frames. -/
  | flushCode (drops : κ → (thread frame : Nat) → Bool)
  /-- Wait until the state is `ready`. -/
  | block (ready : κ → Bool)
  /-- Start a thread, asleep until `hold` is true if there is one, and tell the world. The answer is
  false if it is not admitted. -/
  | spawn (notice : (thread : Nat) → I.Notice) (admit : (thread : Nat) → κ → Option κ)
      (child : UserRegs) (hold : Option (κ → Bool))
  /-- Make a child. The answer is as for `spawn`. -/
  | fork (child : ForkChild I κ)
  /-- Load another program and tell the world. The answer is the registers it starts with. -/
  | exec (g : I.Program) (notice : I.Notice)
  | notify (what : I.Notice)
  /-- Make a request and change the state, in one step. -/
  | send (q : I.Request) (f : κ → κ)
  /-- Wait for a reply that is admitted, which may change the state. Once the state is `ready` the
  wait is sure to end, perhaps without one. -/
