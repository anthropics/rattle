-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Translation
public import X86User.Machine.Interface

/-! An address space: what the kernel has promised a process, which may be less than it has mapped.
A frame names a page of storage. It is the same whether the page is in memory, on disk or not yet
filled, so paging does not change the space. A kernel may give two pages the same frame. -/

@[expose] public section
namespace X86.User

structure Mapping where
  frame : Nat
  (readable writable executable : Bool)
  /-- An access that is not promised faults, or finds this frame or `frame`. -/
  lingers : Option Nat

/-- By page number. -/
abbrev AddressSpace := Table Nat (Option Mapping)

def Mapping.allows (m : Mapping) : AccessKind → Bool
  | .read => m.readable
  | .write => m.writable
  | .execute => m.executable
  | .shadowRead | .shadowWrite => false

def AddressSpace.lookup (space : AddressSpace) (kind : AccessKind) (la : Nat) : Option PAddr :=
  ((space.get (la / pageBytes)).filter (·.allows kind)).map fun m =>
    m.frame * pageBytes + la % pageBytes

/-- A promised access of this kind reaches each of these physical addresses. -/
def AddressSpace.Permits (space : AddressSpace) (kind : AccessKind) (loc : Loc) : Prop :=
  ∀ a, a ∈ loc → ∃ la, space.lookup kind la = some a

/-- The frame that lingers at a page. -/
abbrev AddressSpace.lingering (space : AddressSpace) (page : Nat) : Option Nat :=
  (space.get page).bind (·.lingers)

