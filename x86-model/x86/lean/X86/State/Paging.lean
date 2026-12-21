










  (pkru pkrs : Bits 32)
  cr0 : Cr0
  cr3 : Cr3
  cr4 : Cr4
  efer : Efer
  guest : GuestSpace
  if r.cr4.pcide || r.usesPae then 0 else r.cr3.cacheBits.toNat
  inGuest : Bool
  match r.nested with
  pat : Bits 64
  | _ => false
  | some (.npt _ _) => true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The registers that address translation reads. SDM 3A 5.1, APM 2 5.1. -/
/-- Paging of 32-bit addresses through 8-byte entries. -/
/-- The current address space. -/
/-- The index of the memory type of the root page table. -/
@[expose] public section
def Paging.nested (r : Paging) : Option NestedPaging := r.space.bind (·.nested)
def Paging.pcid (r : Paging) : Bits 12 := if r.cr4.pcide then r.cr3.low else 0#12
def Paging.rootType (r : Paging) : Nat :=
def Paging.space (r : Paging) : Option GuestSpace := if r.inGuest then some r.guest else none
def Paging.usesNpt (r : Paging) : Bool :=
def Paging.usesPae (r : Paging) : Bool := r.cr0.pg && r.cr4.pae && !r.efer.lma
end X86
module
namespace X86
public import X86.State.Control
public import X86.State.GuestSpace
structure Paging where
