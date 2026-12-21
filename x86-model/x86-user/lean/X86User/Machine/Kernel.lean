-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt
public import X86User.Machine.KernelProg

/-! The kernel as a specification. It must restart a fault on a promised page, `pin` a buffer before
a wide `store`, lose the registers that a stay in a real kernel loses, and `drain` before others
rely on its stores. Each thread must belong to one process, `viewOf` may only rearrange the state,
and `fork` and `exec` may fill only unused frames. A page `ahead` has a frame of its own, and keeps
it if use brings it in. A new thread gets an index never used before, so any limit on threads
is in the kernel's own state. -/

@[expose] public section
namespace X86.User

/-- What becomes of an access that the space does not promise. -/
inductive Unpromised
  /-- It is sure to fault. -/
  | faults
  /-- The model makes it fault, and the kernel does its work, though processors may allow it. -/
  | emulated
  /-- It may fault or succeed. -/
  | unspecified
  deriving DecidableEq

/-- Why a thread enters the kernel. -/
inductive KernelEntry
  | syscall
  | fault (e : Exception)
  | interrupt
  | signal
  /-- It is new, and was made by the request `fork`. -/
  | forked

/-- What an act of the world does. -/
structure ActionEffect (κ : Type) where
  /-- The bytes that it must find in memory, and those it leaves. -/
  (reads writes : Bytes)
