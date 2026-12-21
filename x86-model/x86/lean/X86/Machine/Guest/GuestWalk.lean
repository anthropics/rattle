






























           cr4.la57 := o.mode == some .pml5 }
      else .page w.permissions.user w.permissions.writable w.permissions.executable
      w.permissions.accessed && (page.dirty || !acc.needsDirty || Tlb.staysClean cpu page)
    && (w.global || w.pcid == site.pcid) && w.isCleanPage
    && w.tag == Walk.tagOf (o.view r) la w.shift
    (w.faultCause r acc).isNone && (!w.permissions.accessed || (acc.needsDirty && !page.dirty))
    apicPage := r.apicPage.filter fun _ => r.nested.isNone }
    else some ⟨.ofTable r (w.entryAddress table la) (marks := false) (table.patType r), false⟩
    f.asids.has o.asid && (!o.nested || f.nested != .nothing) && (o.mode.isSome || f.pages.isNone)
    frame := a / pageBytes }
    if r.holdsPdptes && w.level == .paePdpt then none
    if r.inGuest && o == r.owner then w.droppedBy r v else w.matchedBy (o.view r) v
    if w.keeps (part r la acc) && (w.faultCause r acc).isNone && (marked || r.usesEpt)
    let marked :=
    let purpose := if r.nested.isNone && w.shift != 12 then GuestAccessKind.largePage
    linear := q.linear?.map (·.1.toNat / pageBytes), code := q.linear?.any (·.2.isFetch)
    mode := if r.cr0.pg then some (Walk.topLevel r) else none
    Option NestedAccess :=
    then some ⟨⟨w.target page la, acc, purpose, page.patType r⟩, marked⟩ else none
  /-- The page of the interrupt controller, without a second table. -/
  /-- The top level, or nothing if paging was off. -/
  /-- There is a second table. -/
  apicPage : Option ApicPage
  asid : Bits 32
  deriving DecidableEq
  eptRoot : Option PAddr
  final : Bool
  first : Option Walk
  if f.writeBack then writeBackType else if now == writeBackType then 0#8 else now
  if site.linear.isSome && o.eptRoot.isSome && o.eptRoot == site.eptRoot && o.asid == site.asid
  if x.purpose.isTable then GuestAccess.ofTable r x.address (marks := true) writeBackType else x
  let kind := if marks || r.nested.any (·.readsAsWrite) then AccessKind.write else .read
  let la := Bits.ofNat 64 (site.linear.getD 0 * pageBytes)
  let now := Bits.lane r.pat 8 f.type
  let purpose := GuestAccessKind.page (x.first.all (·.permissions.user)) true true
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  mode : Option PageLevel
  nested : Bool
  second : Option NestedWalk
  target : GuestAccess
  then { w with dropped := ⟨Walk.tagOf (o.view r) la 12, site.code⟩ :: w.dropped } else w
  x.first.all (·.permits r acc) && x.second.all (·.allows ⟨0, acc, purpose, writeBackType⟩)
  { asid := r.asid, eptRoot := r.nested.bind (·.eptRoot), nested := r.nested.isSome
  { asid := r.asid, eptRoot := r.owner.eptRoot, pcid := r.pcid
  { r with efer.lma := o.mode == some .pml4 || o.mode == some .pml5
  | .ept _ c => c.accessedDirty
  | .ept root _ => some root
  | .failed _ => false
  | .failed _ => none
  | .flush f =>
  | .invept root => o.eptRoot.any fun own => root.all (· == own)
  | .newControls => o.asid == r.asid && o.mode.isNone && r.cr0.pg
  | .npt _ _ => none
  | .npt _ c => !c.rogpt
  | .ok _ => true
  | .page page =>
  | .page page =>
  | .page page => !(page.dirty && w.permissions.accessed)
  | .page page => !page.dirty
  | .page page => r.onApicAccessPage page.base
  | .pageFault (.nested f) => f.reachesApic
  | .pageFault _ => true
  | .table _ => !w.permissions.accessed
  | .table table =>
  | .walkRead _ bytes => .ofTable r (bytes.loc.headD 0) (marks := false) writeBackType
  | .walkRead faults bytes => .walkRead faults (bytes.map fun x => (f x.1, x.2))
  | .walkUpdate changes => .ofTable r ((changes.map (·.addr)).headD 0) (marks := true) writeBackType
  | .walkUpdate changes => .walkUpdate (changes.map fun x => { x with addr := f x.addr })
  | _ => .ofTable r 0 (marks := false) writeBackType
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => o.asid == r.asid && o.mode.isSome
  | e => e
  | v => o.reachedBy r v &&
  ⟨a, ⟨kind, .user, .b64⟩, .table, type⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Walks of a guest's own tables: whose they are, and what they need of the second table. -/
/-- A page whose accessed or dirty flag is clear. -/
/-- A table that is read may be written next. -/
/-- An access that a lookup makes through the second table, and whether it is the last. -/
/-- Only the running guest's top entries are pinned. SDM 3C 31.4.3.1, APM 2 15.16.1. -/
/-- Registers in which addresses are as wide as in the owner's mode. -/
/-- The access through the second table that the walk needs next. Under EPT a page may fault in the
/-- The answer reaches the page, so it waits for the guest's own flags. SDM 3C 32.4.1. -/
/-- The entry that gave `w` lacks a flag that the access needs. -/
/-- The top entries of PAE paging come from registers only. SDM 3C 31.3.1. -/
/-- The walks that lead to a page. A guest may have paging off, or no second table. -/
/-- Under EPT, an exit drops the clean page of its linear address. SDM 3C 31.4.3.1. -/
/-- What a guest's walk is filed under, with the mode it was made in. -/
/-- Whether reading a guest's table counts as a write. SDM 3C 31.3.5, APM 2 15.25.5. -/
/-- Write-back if it was so when found, else the type that its PAT index now selects, with
@[expose] public section
def GuestAccess.asWrite (x : GuestAccess) (r : Paging) : GuestAccess :=
def GuestAccess.ofTable (r : Paging) (a : PAddr) (marks : Bool) (type : Byte) : GuestAccess :=
def Lookup.site (q : Lookup) (r : Paging) (a : PAddr) : GuestUse :=
def MemEvent.moved (f : PAddr → PAddr) : MemEvent → MemEvent
def MemEvent.tableAccess (r : Paging) : MemEvent → GuestAccess
def NestedPaging.eptRoot : NestedPaging → Option PAddr
def NestedPaging.readsAsWrite : NestedPaging → Bool
def Paging.holdsPdptes (r : Paging) : Bool := r.usesEpt && r.usesPae
def Paging.owner (r : Paging) : WalkOwner :=
def Paging.usesEpt (r : Paging) : Bool := (r.nested.bind (·.eptRoot)).isSome
def PhysFrame.patType (f : PhysFrame) (r : Paging) : Byte :=
def Translation.isPageFault : Translation → Bool
def Translation.reachesPage : Translation → Bool
def Walk.endsOnApic (w : Walk) (r : Paging) : Bool :=
def Walk.isCleanPage (w : Walk) : Bool :=
def Walk.lacksFlag (w : Walk) : Bool :=
def Walk.nestedAccess (w : Walk) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) :
def Walk.unmarked (w : Walk) (r : Paging) (acc : Access) : Bool :=
def WalkOwner.drops (o : WalkOwner) (w : Walk) (r : Paging) : TlbOp → Bool
def WalkOwner.reachedBy (o : WalkOwner) (r : Paging) : TlbOp → Bool
def WalkOwner.sameKey (a b : WalkOwner) : Bool := a.asid == b.asid && a.eptRoot == b.eptRoot
def WalkOwner.settle (o : WalkOwner) (w : Walk) (r : Paging) (site : GuestUse) : Walk :=
def WalkOwner.view (o : WalkOwner) (r : Paging) : Paging :=
def WalkPair.permits (x : WalkPair) (r : Paging) (acc : Access) : Bool :=
end X86
module
namespace X86
public import X86.Machine.Guest.NestedWalk
public import X86.Machine.Tlb
second table before its own flags are set. -/
structure NestedAccess where
structure WalkOwner where
structure WalkPair where
uncached in place of write-back. -/
