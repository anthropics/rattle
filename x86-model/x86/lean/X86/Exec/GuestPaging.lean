
















        && !(w.next cpu r a e).permissions.accessed)
        && (w.next cpu r x.address e).setsDirty x)
        && g.marksBelow r w && x.access.stores)
        (g.logging r x page).add ((w.next cpu r x.address e).dirtied page))
        v.fault (.ofTable r a (marks := true) writeBackType) cause, g)
      (p.allows .refusingEntryMarked && old.allows x && !(page.dirty && old.permissions.accessed)
      (some ((Tlb.read (!x.2.isFetch) (w.entry table x.1) e).moved (v.target page)),
      (Tlb.markEvent (w.entry table a) e w.owner.setAccessed, g.add (w.next cpu r a e).accessed)
      (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty,
      (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty, g.logging r x now)
      (Tlb.read (faults := false) (w.entry table a) e, g.add (w.next cpu r a e))
      (w.address page isRam r x)
      (w.fault x cause)
      (w.next cpu r x.address e).fault x cause)
    guardThen
    guardThen (!(w.next cpu r a e).failed && g.accessesBelow r w
    guardThen (!(w.next cpu r a e).failed || p.allows .earlyWalkFault)
    guardThen (!table.holdsNested isRam r) (w.fault x .misplaced)
    guardThen (!w.settled.contains site || p.allows .nestedFaultKeepsPage)
    guardThen (!y.2.1.isPageFault) (m, g.setWalks r y.2.2)
    guardThen ((w.failed && site.code) || (!w.failed && p.allows .spuriousPageFault))
    guardThen (g.logFull r && w.lacksFlag x) (none, w.fault x .logFull)
    guardThen (g.marksBelow r w && x.access.stores && !page.dirty
    guardThen (g.mustWrite cpu r x.1 x.2 w e)
    guardThen (x.final || !y.2.reachesPage) (y.1, y.2, g)
    guardThen x.purpose.isTable y
    guardThen y.2.1.isPageFault (m, y.2.1, g.setWalks r y.2.2)
    let a := w.entryAddress table x.1
    let cause ← g.faultCause r (w.next cpu r x.address e) x site
    let cause ← v.faultCause (.ofTable r a (marks := true) writeBackType) (q.site r a)
    let m ← (g.places r (← y.1))[k]?
    let m ← (g.placesOf r (g.nestedAccesses cpu r q) y.1)[k]?
    let now ← (w.next cpu r x.address e).result.page?
    let old ← (g.lookup r x.address)[j]?
    let page ← (w.next cpu r x.address e).result.page?
    let page ← old.result.page?
    let page ← v.serves (.ofTable r a (marks := false) writeBackType)
    let table ← w.result.table?
    let table ← w.result.table?
    let table ← w.result.table?
    let table ← w.result.table?
    let table ← w.result.table?
    let table ← w.result.table?
    let v ← (g.lookup r a)[k]?
    let w ← ((g.walks r).lookup r x.1)[j]?
    let w ← (g.lookup r a)[k]?
    let w ← (g.lookup r a)[k]?
    let w ← (g.lookup r x.address)[k]?
    let w ← (g.lookup r x.address)[k]?
    let w ← (g.lookup r x.address)[k]?
    let w ← (g.lookup r x.address)[k]?
    let w ← (g.lookup r x.address)[k]?
    let x ← (g.nestedAccesses cpu r q)[j]?
    let x ← (g.uses cpu r q)[j]?
    let x ← q.linear?
    let x ← q.linear?
    let x ← q.linear?
    let x ← q.linear?
    let y ← resolve p cpu isRam r g e (q.site r x.target.address) x.target second
    let y ← setNestedDirty p cpu r g e x k
    let y ← Tlb.fill p cpu r (g.walks r) e first
    let y ← Tlb.setDirty p cpu r x.1 x.2 (g.walks r) e i j
    let y ← Tlb.translate p cpu (fun _ => true) r x.1 x.2 (g.walks r) e first
    let y ← Tlb.translate p cpu isRam r x.1 x.2 (g.walks r) e first
    pure (none, ← consult p isRam r site x w)
    pure (some (Tlb.read (!site.code) (w.entry table x.address) e),
    pure (← (g.places r y.1)[k]?, g.setWalks r y.2)
    pure (← (g.places r y.1)[k]?, g.setWalks r y.2)
    TranslateOracle → Option (Option MemEvent × Translation)
  (e : PageEntry)
  match w.faultCause x site, w.result with
  | .apart i j k => do
  | .apart j k => do
  | .cached k => do
  | .extend k a => do
  | .fault k => do
  | .guest first k => do
  | .guest first k => do
  | .largeApic => guardThen (g.largeOnApic r x) (none, allowedBut x .apicPage)
  | .logFull k => do
  | .mark k => do
  | .markRefused j k => do
  | .nested _ _ => true
  | .nested j k => do setNestedDirty p cpu r g e (← (g.uses cpu r q)[j]?) k
  | .nested j second => do
  | .noWalk => do pure (none, ← unwalked isRam r x (NestedWalk.root r))
  | .noWalk | .cached _ | .setDirty _ | .fault _ | .outsideRam _ _ | .logFull _ | .largeApic
  | .placed first k => do
  | .setAccessed k a => do
  | .setDirty _ | .outsideRam _ _ | .placed _ _ | .nested _ _ | .markRefused _ _ => none
  | .tableDirty q j k => do
  | .wideTable => guardThen (g.marksBeyond r site x) (none, .unmodelled)
  | .wideTable => none
  | _ => false
  | apart (old table : Nat)
  | apart (old table place : Nat)
  | extend (table : Nat) (a : PAddr)
  | guest (first : FillOracle) (place : Nat)
  | guest (first : TranslateOracle) (place : Nat)
  | mark (table : Nat)
  | nested (need : Nat) (dirty : DirtyOracle)
  | none => some (unnestedAddress isRam r x)
  | none, .table table =>
  | none, _ => (w.serves x).bind fun page =>
  | setAccessed (table : Nat) (a : PAddr)
  | some cause, _ =>
  | some root => guardThen (!root.covers x.address) (NestedWalk.beyond x)
  | tableDirty (q : Lookup) (need : Nat) (dirty : DirtyOracle)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Executable versions of the paging rules for guests. -/
@[expose] public section
def consult (site : GuestUse) (x : GuestAccess) (w : NestedWalk) : Option Translation :=
def fill : GuestFillOracle → Option (MemEvent × GuestTlb)
def GuestDirtyOracle.isNested : GuestDirtyOracle → Bool
def resolve (site : GuestUse) (x : GuestAccess) :
def setDirty (q : Lookup) : GuestDirtyOracle → Option (MemEvent × GuestTlb)
def setNestedDirty (x : GuestAccess) : DirtyOracle → Option (MemEvent × GuestTlb)
def translate (q : Lookup) : TranslateOracle → Option (Option MemEvent × Translation × GuestTlb)
def unwalked (x : GuestAccess) : Option NestedWalk → Option Translation
end GuestTlb
end X86
inductive DirtyOracle
inductive GuestDirtyOracle
inductive GuestFillOracle
module
namespace GuestTlb
namespace X86
public import X86.Exec.Paging
public import X86.Machine.Guest.GuestPaging
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb)
