


































      || (s.mem.prefetched.get (.thread j)).all (!overlap x.loc ·.bytes.loc))
    && (!s.mem.avoids (.thread j) [a] || (x.isLooseInput && writes.contains a))
    (all.filter (·.buffer.kind == kind)).flatMap (·.loc)
    (s.threads.get j).isAbsent
    .inKernel { pins with contested := pins.underLoose loc ++ pins.contested } rest
    if (s.threads.get i).contested.isEmpty then none else some q
    if f old == old then [] else loc
    let all := rest.uses.map (·.pin space) ++ pins.held.filter (!·.isLooseInput)
    let old := seen.read (8 * loc.length) loc
    overlap x.loc ((s.threads.get j).updates space seen ++ (s.threads.get j).accesses space kind)
    some ((s.loc K x).map (s.memView i).get)
    || (x.buffer.kind == .write && uses .read)
  !seen.isEmpty && !seen.all (s.pinnedForWrite.filter (· / pageBytes == frame)).contains
  (!s.yields x && !s.mem.avoids (.thread j) x.loc) || (!x.loose && uses .write)
  ((pins.filter (·.isLooseInput)).flatMap (·.loc)).map ((s.memView i).write filled).get
  (t.pinned.filter (·.buffer.kind == .write)).flatMap (·.loc)
  a ∈ s.pinnedForWrite ∨ (s.space K).Unreachable a ∧ K.forgets s.kernel (a / pageBytes) = true
  else none
  if x.accessible (s.reach K) && !overlap (s.loc K x) s.pinnedForWrite then
  let filled := junk.filter ((s.setThread i .absent).pinnedForWrite.contains ·.1)
  let seen := (List.range' (frame * pageBytes) pageBytes).filter ((s.memView i).get · != 0#8)
  let seen := if x.buffer.kind == .write then junk else s.memView j
  let space := (s.seenBy K j).reach K
  let t := s.threads.get j
  let uses := fun kind =>
  let writes := t.updates ((s.seenBy K j).reach K) (s.memView j) ++ t.pinnedForWrite
  loc.filter fun a => pins.held.any fun x => x.loose && x.loc.contains a
  match s.threads.get i with
  may change only input.
  s.holdsUnpinned (K.effectOf s.kernel a).reads && !(K.effectOf s.kernel a).next.isEmpty
  s.mem.contents.holds (dropLoc s.pinnedForWrite bytes)
  that keeps every value or a loose pin, which get any value.
  x.buffer.accessible space && x.buffer.loc space == x.loc
  x.isLooseInput || (x.loose && (List.range s.threads.length).all fun j =>
  x.loose && x.loc.contains a
  | .ask (.pinLoose _) _ => []
  | .inKernel _ (.ask (.receive q _ _) _) =>
  | .inKernel _ (.ask (.rmw a _) _) => (Buffer.word32 a .write).loc space
  | .inKernel pins _ => pins.held
  | .inKernel pins _ => pins.underLoose pins.contested
  | .inKernel pins rest =>
  | .inKernel pins rest, kind =>
  | .pinLoose buffer => before.filter (!(buffer.loc space).contains ·)
  | .pinLoose buffer => { buffer.pin space with loose := true } :: before
  | .pinRead buffer | .pin buffer => buffer.pin space :: before
  | .running _ _ (.ask (.fetch loc) _), .read => loc
  | .running _ _ (.ask (.rmw _ loc f) _) =>
  | .unpin kept => before.filter (kept ·.buffer)
  | _ => []
  | _ => []
  | _ => []
  | _ => before
  | _ => before
  | _ => none
  | _, _ => []
  | rest => rest.ranges
  | t => t
  ⟨q.pinnedAfter space pins.held, pins.written, q.contestedAfter space pins.contested⟩
- Bytes that the kernel may be filling, perhaps in pieces, may be read by a load, a locked update
- Bytes under a pin that `yields` may be written, and may then be contested, but a locked update
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Bytes being filled -/
/-! ## Loose pins -/
/-! ## Races -/
/-! The kernel keeps a buffer pinned until it unpins it or the thread leaves the kernel. A race on a
/-- A new loose pin has no contested bytes. -/
/-- As `ranges`, but a loose pin counts only once it is held. -/
/-- Memory and the kernel hold what the act finds, except in bytes pinned for writing. -/
/-- Others may store to it: loose input, or loose output that no thread holds as fetched code. -/
/-- The bytes a thread is about to use or has pinned, for one kind of access. In user code only
/-- The bytes of a locked update that is next, unless user code keeps what it has `seen`. -/
/-- The bytes that the kernel may be filling for a thread. -/
/-- The contested bytes that are still under a loose pin. -/
/-- The input among these pins of thread `i`, with `junk` where others may be filling it. -/
/-- The kernel may be filling the byte, or it is outside the space in a frame that the kernel
/-- The request whose reply the thread waits for, with contested bytes. -/
/-- The space still grants the buffer, at the same physical addresses. -/
/-- The thread sees more than zeros in the frame, outside bytes pinned for writing. -/
/-- Those of the bytes that are under a loose pin become contested. -/
/-- Thread `j` has buffered a store to a pin that does not yield, writes one that is not loose, or
/-- Thread `j` has buffered a store to this byte of a loose pin or, if it is input, may write it. -/
/-- What is pinned after a request. -/
/-- What the thread sees in a buffer that is within reach and not pinned for writing. -/
@[expose] public section
`forgets`. Otherwise a load under way when its page is taken away finds the bytes of that page. -/
A change of the frames under a pinned buffer is outside the model too. -/
abbrev KernelReq.pinsAfter (space : AddressSpace) (pins : Pins) (q : KernelReq I κ) : Pins :=
abbrev Pins.intact (pins : Pins) (space : AddressSpace) : Bool := pins.held.all (·.intact space)
abbrev UserMachine.holdsUnpinned (bytes : Bytes) : Bool :=
def Buffer.pin (x : Buffer) (space : AddressSpace) : Pin := ⟨x, x.loc space, false⟩
def dropLoc (loc : Loc) (bytes : Bytes) : Bytes := bytes.filter (!loc.contains ·.1)
def KernelProg.uses : KernelProg I κ UserRegs → List Buffer
def KernelReq.contestedAfter (space : AddressSpace) (before : Loc) : KernelReq I κ → Loc
def KernelReq.pinnedAfter (space : AddressSpace) (before : List Pin) : KernelReq I κ → List Pin
def Pin.intact (x : Pin) (space : AddressSpace) : Bool :=
def Pin.isLooseInput (x : Pin) : Bool := x.loose && x.buffer.kind == .read
def Pins.underLoose (pins : Pins) (loc : Loc) : Loc :=
def Thread.accesses (space : AddressSpace) : Thread I κ → AccessKind → Loc
def Thread.contest (loc : Loc) : Thread I κ → Thread I κ
def Thread.contested : Thread I κ → Loc
def Thread.pinned : Thread I κ → List Pin
def Thread.pinnedForWrite (t : Thread I κ) : Loc :=
def Thread.updates (space : AddressSpace) (seen : Contents) : Thread I κ → Loc
def UserMachine.accepts (a : I.Act) : Bool :=
def UserMachine.contests (j : Nat) (a : PAddr) (x : Pin) : Bool :=
def UserMachine.disturbed (i : Nat) : Option I.Request :=
def UserMachine.input (i : Nat) (junk : Bytes) (pins : List Pin) : List Byte :=
def UserMachine.nonzero (i : Nat) (frame : Nat) : Bool :=
def UserMachine.peek (i : Nat) (x : Buffer) : Option (List Byte) :=
def UserMachine.pinnedForWrite : Loc := s.threads.flatMap Thread.pinnedForWrite
def UserMachine.racesWith (j : Nat) (junk : Contents) (x : Pin) : Bool :=
def UserMachine.Unknown (a : PAddr) : Prop :=
def UserMachine.yields (x : Pin) : Bool :=
end X86.User
fetches count, as reads. Loose input does not count. -/
module
namespace X86.User
pinned buffer is outside the model, with two exceptions.
public import X86User.Machine.UserMachine
reads one that the kernel may be filling. A locked update reads and writes, and may find `junk` in
such bytes. -/
variable {I : Interface} {κ : Type} (K : Kernel I κ) (s : UserMachine I κ)
