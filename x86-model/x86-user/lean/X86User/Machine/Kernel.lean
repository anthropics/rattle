










    (la : U64) (a : PAddr) : Prop :=
  (firstFrame frames : Nat)
  (K.space x).MayMap kind la.toNat a ∧ K.unpromised x kind la = .unspecified
  (reads writes : Bytes)
  .ofFn fun page => ((K.space x).get page).or ((K.ahead x).get page)
  /-- A load may find anything in the frame while no promised access reaches it. -/
  /-- From the registers with which user code would go on to those with which it does. -/
  /-- It is new, and was made by the request `fork`. -/
  /-- It is sure to fault. -/
  /-- It may fault or succeed. -/
  /-- Pages outside the space that only requests of the kernel may use. -/
  /-- The bytes that it must find in memory, and those it leaves. -/
  /-- The model makes it fault, and the kernel does its work, though processors may allow it. -/
  /-- The state as the thread sees it. -/
  /-- The states that it may leave. There are none if the state is not as the act says. -/
  /-- The thread has a signal to take, or acts so. -/
  /-- The thread uses tile data without a fault. With `none`, each instruction may find either. -/
  /-- The ways to load the next program of a thread. -/
  ahead : κ → AddressSpace
  contents : Contents
  deriving DecidableEq
  effectOf : κ → I.Act → ActionEffect κ
  enter : (thread : Nat) → UserRegs → KernelEntry → KernelProg I κ UserRegs
  forgets : κ → (frame : Nat) → Bool
  hasTiles : κ → (thread : Nat) → Option Bool
  Loads : κ → (thread : Nat) → I.Program → NewImage κ → Prop
  next : List κ
  regs : UserRegs
  signalPending : κ → (thread : Nat) → Bool
  space : κ → AddressSpace
  state : κ
  unpromised : κ → AccessKind → U64 → Unpromised
  viewOf : (thread : Nat) → κ → κ
  | emulated
  | fault (e : Exception)
  | faults
  | forked
  | interrupt
  | signal
  | syscall
  | unspecified
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The kernel as a specification. It must restart a fault on a promised page, `pin` a buffer before
/-- A kernel with state `κ`. All but `viewOf` and `effectOf` take the state as a thread sees it. -/
/-- A loaded program. The first `frames` frames of `contents` go to those from `firstFrame` on. -/
/-- An `unspecified` access may reach byte `a`. -/
/-- What an act of the world does. -/
/-- What becomes of an access that the space does not promise. -/
/-- What the requests of the kernel may use. -/
/-- Why a thread enters the kernel. -/
@[expose] public section
a wide `store`, lose the registers that a stay in a real kernel loses, and `drain` before others
and `fork` and `exec` may fill only unused frames. A page `ahead` has a frame of its own, and keeps
def Kernel.MayReach {I : Interface} {κ : Type} (K : Kernel I κ) (x : κ) (kind : AccessKind)
def Kernel.reach {I : Interface} {κ : Type} (K : Kernel I κ) (x : κ) : AddressSpace :=
end X86.User
inductive KernelEntry
inductive Unpromised
is in the kernel's own state. -/
it if use brings it in. A new thread gets an index never used before, so any limit on threads
module
namespace X86.User
public import X86.State.Interrupt
public import X86User.Machine.KernelProg
rely on its stores. Each thread must belong to one process, `viewOf` may only rearrange the state,
structure ActionEffect (κ : Type) where
structure Kernel (I : Interface) (κ : Type) where
structure NewImage (κ : Type) where
