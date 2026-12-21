-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.UserMachine

/-! The kernel keeps a buffer pinned until it unpins it or the thread leaves the kernel. A race on a
pinned buffer is outside the model, with two exceptions.
- Bytes that the kernel may be filling, perhaps in pieces, may be read by a load, a locked update
  that keeps every value or a loose pin, which get any value.
- Bytes under a pin that `yields` may be written, and may then be contested, but a locked update
  may change only input.

A change of the frames under a pinned buffer is outside the model too. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type} (K : Kernel I κ) (s : UserMachine I κ)

def Buffer.pin (x : Buffer) (space : AddressSpace) : Pin := ⟨x, x.loc space, false⟩

/-- The space still grants the buffer, at the same physical addresses. -/
def Pin.intact (x : Pin) (space : AddressSpace) : Bool :=
  x.buffer.accessible space && x.buffer.loc space == x.loc

abbrev Pins.intact (pins : Pins) (space : AddressSpace) : Bool := pins.held.all (·.intact space)

/-- What is pinned after a request. -/
def KernelReq.pinnedAfter (space : AddressSpace) (before : List Pin) : KernelReq I κ → List Pin
  | .pinRead buffer | .pin buffer => buffer.pin space :: before
  | .pinLoose buffer => { buffer.pin space with loose := true } :: before
  | .unpin kept => before.filter (kept ·.buffer)
  | _ => before

/-- A new loose pin has no contested bytes. -/
def KernelReq.contestedAfter (space : AddressSpace) (before : Loc) : KernelReq I κ → Loc
  | .pinLoose buffer => before.filter (!(buffer.loc space).contains ·)
  | _ => before

abbrev KernelReq.pinsAfter (space : AddressSpace) (pins : Pins) (q : KernelReq I κ) : Pins :=
  ⟨q.pinnedAfter space pins.held, pins.written, q.contestedAfter space pins.contested⟩

def Thread.pinned : Thread I κ → List Pin
  | .inKernel pins _ => pins.held
  | _ => []

/-! ## Bytes being filled -/

/-- The bytes that the kernel may be filling for a thread. -/
def Thread.pinnedForWrite (t : Thread I κ) : Loc :=
  (t.pinned.filter (·.buffer.kind == .write)).flatMap (·.loc)

def UserMachine.pinnedForWrite : Loc := s.threads.flatMap Thread.pinnedForWrite

/-- The kernel may be filling the byte, or it is outside the space in a frame that the kernel
`forgets`. Otherwise a load under way when its page is taken away finds the bytes of that page. -/
def UserMachine.Unknown (a : PAddr) : Prop :=
  a ∈ s.pinnedForWrite ∨ (s.space K).Unreachable a ∧ K.forgets s.kernel (a / pageBytes) = true

/-- The thread sees more than zeros in the frame, outside bytes pinned for writing. -/
def UserMachine.nonzero (i : Nat) (frame : Nat) : Bool :=
  let seen := (List.range' (frame * pageBytes) pageBytes).filter ((s.memView i).get · != 0#8)
  !seen.isEmpty && !seen.all (s.pinnedForWrite.filter (· / pageBytes == frame)).contains

/-- What the thread sees in a buffer that is within reach and not pinned for writing. -/
def UserMachine.peek (i : Nat) (x : Buffer) : Option (List Byte) :=
  if x.accessible (s.reach K) && !overlap (s.loc K x) s.pinnedForWrite then
    some ((s.loc K x).map (s.memView i).get)
  else none

def dropLoc (loc : Loc) (bytes : Bytes) : Bytes := bytes.filter (!loc.contains ·.1)

abbrev UserMachine.holdsUnpinned (bytes : Bytes) : Bool :=
  s.mem.contents.holds (dropLoc s.pinnedForWrite bytes)

/-- Memory and the kernel hold what the act finds, except in bytes pinned for writing. -/
def UserMachine.accepts (a : I.Act) : Bool :=
  s.holdsUnpinned (K.effectOf s.kernel a).reads && !(K.effectOf s.kernel a).next.isEmpty

