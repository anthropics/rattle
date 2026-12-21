-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Tlb
public import X86.Machine.Guest.NestedWalk

/-! Walks of a guest's own tables: whose they are, and what they need of the second table. -/

@[expose] public section
namespace X86

/-- What a guest's walk is filed under, with the mode it was made in. -/
structure WalkOwner where
  asid : Bits 32
  eptRoot : Option PAddr
  /-- There is a second table. -/
  nested : Bool
  /-- The top level, or nothing if paging was off. -/
  mode : Option PageLevel
  /-- The page of the interrupt controller, without a second table. -/
  apicPage : Option ApicPage
  deriving DecidableEq

/-- An access that a lookup makes through the second table, and whether it is the last. -/
structure NestedAccess where
  target : GuestAccess
  final : Bool

/-- The walks that lead to a page. A guest may have paging off, or no second table. -/
structure WalkPair where
  first : Option Walk
  second : Option NestedWalk

def WalkPair.permits (x : WalkPair) (r : Paging) (acc : Access) : Bool :=
  let purpose := GuestAccessKind.page (x.first.all (·.permissions.user)) true true
  x.first.all (·.permits r acc) && x.second.all (·.allows ⟨0, acc, purpose, writeBackType⟩)

def NestedPaging.eptRoot : NestedPaging → Option PAddr
  | .ept root _ => some root
  | .npt _ _ => none

def Paging.usesEpt (r : Paging) : Bool := (r.nested.bind (·.eptRoot)).isSome

/-- The top entries of PAE paging come from registers only. SDM 3C 31.3.1. -/
def Paging.holdsPdptes (r : Paging) : Bool := r.usesEpt && r.usesPae

def Paging.owner (r : Paging) : WalkOwner :=
  { asid := r.asid, eptRoot := r.nested.bind (·.eptRoot), nested := r.nested.isSome
    mode := if r.cr0.pg then some (Walk.topLevel r) else none
    apicPage := r.apicPage.filter fun _ => r.nested.isNone }

def Lookup.site (q : Lookup) (r : Paging) (a : PAddr) : GuestUse :=
  { asid := r.asid, eptRoot := r.owner.eptRoot, pcid := r.pcid
    linear := q.linear?.map (·.1.toNat / pageBytes), code := q.linear?.any (·.2.isFetch)
    frame := a / pageBytes }

def WalkOwner.sameKey (a b : WalkOwner) : Bool := a.asid == b.asid && a.eptRoot == b.eptRoot

/-- Registers in which addresses are as wide as in the owner's mode. -/
def WalkOwner.view (o : WalkOwner) (r : Paging) : Paging :=
  { r with efer.lma := o.mode == some .pml4 || o.mode == some .pml5
           cr4.la57 := o.mode == some .pml5 }

def WalkOwner.reachedBy (o : WalkOwner) (r : Paging) : TlbOp → Bool
  | .flush f =>
    f.asids.has o.asid && (!o.nested || f.nested != .nothing) && (o.mode.isSome || f.pages.isNone)
  | _ => o.asid == r.asid && o.mode.isSome

/-- Only the running guest's top entries are pinned. SDM 3C 31.4.3.1, APM 2 15.16.1. -/
def WalkOwner.drops (o : WalkOwner) (w : Walk) (r : Paging) : TlbOp → Bool
  | .invept root => o.eptRoot.any fun own => root.all (· == own)
  | .newControls => o.asid == r.asid && o.mode.isNone && r.cr0.pg
  | v => o.reachedBy r v &&
    if r.inGuest && o == r.owner then w.droppedBy r v else w.matchedBy (o.view r) v

/-- Whether reading a guest's table counts as a write. SDM 3C 31.3.5, APM 2 15.25.5. -/
def NestedPaging.readsAsWrite : NestedPaging → Bool
  | .ept _ c => c.accessedDirty
  | .npt _ c => !c.rogpt

/-- Write-back if it was so when found, else the type that its PAT index now selects, with
uncached in place of write-back. -/
