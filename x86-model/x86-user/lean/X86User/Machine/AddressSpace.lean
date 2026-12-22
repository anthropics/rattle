


















    m.frame * pageBytes + la % pageBytes
    Prop where
    space.Unreachable a ∧ ∀ old, space.lingering (la / pageBytes) = some old → old = a / pageBytes
  ((space.get (la / pageBytes)).filter (·.allows kind)).map fun m =>
  (List.range' x.start.toNat x.size).map (space.lookup x.kind)
  (readable writable executable : Bool)
  (space.get page).bind (·.lingers)
  (x.addresses space).all Option.isSome
  /-- An access that is not promised faults, or finds this frame or `frame`. -/
  frame : (space.get (la / pageBytes)).map (·.frame) = some (a / pageBytes) ∨
  frame : Nat
  kind : AccessKind
  let left := (space.get (la.toNat / pageBytes)).filter (·.lingers.isSome && acc.kind == .read)
  lingers : Option Nat
  match space.lookup acc.kind la.toNat, left with
  offset : a % pageBytes = la % pageBytes
  refused : space.lookup kind la = none
  size : Nat
  start : U64
  | .execute => m.executable
  | .read => m.readable
  | .shadowRead | .shadowWrite => false
  | .write => m.writable
  | none, none => .pageFault .notPresent
  | none, some m => .ok (m.frame * pageBytes + la.toNat % pageBytes)
  | some a, _ => .ok a
  ∀ a, a ∈ loc → ∃ la, space.lookup kind la = some a
  ∀ kind la, space.lookup kind la ≠ some a
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! An address space: what the kernel has promised a process, which may be less than it has mapped.
/-- A load where a frame lingers finds the page's own frame instead of a fault. Any refusal counts
/-- A promised access of this kind reaches each of these physical addresses. -/
/-- By page number. -/
/-- Consecutive bytes, for one kind of access. -/
/-- No promised access reaches the byte. -/
/-- The frame that lingers at a page. -/
/-- Where an access that is not promised may lead: to the frame of its page, or out of the space,
@[expose] public section
A frame names a page of storage. It is the same whether the page is in memory, on disk or not yet
abbrev AddressSpace := Table Nat (Option Mapping)
abbrev AddressSpace.lingering (space : AddressSpace) (page : Nat) : Option Nat :=
abbrev Buffer.forStore (a : U64) (bytes : List Byte) : Buffer := ⟨a, bytes.length, .write⟩
abbrev Buffer.word32 (a : U64) (kind : AccessKind) : Buffer := ⟨a, 4, kind⟩
and then to the frame that lingers there, if one does. -/
as not present. -/
def AddressSpace.lookup (space : AddressSpace) (kind : AccessKind) (la : Nat) : Option PAddr :=
def AddressSpace.Permits (space : AddressSpace) (kind : AccessKind) (loc : Loc) : Prop :=
def AddressSpace.translate (space : AddressSpace) (la : U64) (acc : Access) : Translation :=
def AddressSpace.Unreachable (space : AddressSpace) (a : PAddr) : Prop :=
def Buffer.accessible (x : Buffer) (space : AddressSpace) : Bool :=
def Buffer.addresses (x : Buffer) (space : AddressSpace) : List (Option PAddr) :=
def Buffer.loc (x : Buffer) (space : AddressSpace) : Loc := (x.addresses space).filterMap fun a => a
def Mapping.allows (m : Mapping) : AccessKind → Bool
end X86.User
filled, so paging does not change the space. A kernel may give two pages the same frame. -/
module
namespace X86.User
public import X86.State.Translation
public import X86User.Machine.Interface
structure AddressSpace.MayMap (space : AddressSpace) (kind : AccessKind) (la : Nat) (a : PAddr) :
structure Buffer where
structure Mapping where
