












        ((g.logging r x page).add ((w.next cpu r x.address e).dirtied page))
        ((w.next cpu r x.address e).fault x cause)
        (g.add (w.next cpu r a e).accessed)
        (g.logging r x now)
        (Lookup.site (.linear la acc) r a) = some cause) :
        (some ((Tlb.read (!acc.isFetch) (w.entry table la) e).moved (v.target page)))
        (v.fault (.ofTable r a (marks := true) writeBackType) cause) g
      ((g.walks r).lookup r (Bits.ofNat 64 (page * pageBytes))).any (·.lacksFlag)
      (above : g.marksBelow r w) (write : x.access.stores)
      (above : g.marksBelow r w) (write : x.access.stores)
      (allowed : (w.failed && site.code) || (!w.failed && p.allows .spuriousPageFault))
      (allowed : p.allows .refusingEntryMarked)
      (allows : (w.next cpu r x.address e).setsDirty x) :
      (allows : old.allows x) (unmarked : (page.dirty && old.permissions.accessed) = false)
      (clear : (w.next cpu r a e).permissions.accessed = false) :
      (dirty : SetNestedDirty p cpu r g x e g') : Fill e g'
      (ends : x.final || !a.reachesPage) : Translate q e a g
      (entry : a = w.entryAddress table la) (through : v ∈ g.lookup r a)
      (first : Tlb.Fill p cpu r (g.walks r) e t) (placed : e' ∈ g.places r e) :
      (first : Tlb.SetDirty p cpu r la acc (g.walks r) e t) (placed : e' ∈ g.places r e) :
      (first : Tlb.Translate p cpu (fun _ => true) r la acc (g.walks r) (some e) a t)
      (held : w ∈ (g.walks r).lookup r la) (reached : w.result = .table table)
      (held : w ∈ g.lookup r a) (reached : w.result = .table table)
      (held : w ∈ g.lookup r a) (reached : w.result = .table table)
      (held : w ∈ g.lookup r x.address) (full : g.logFull r && w.lacksFlag x) :
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (held : w ∈ g.lookup r x.address) (refused : w.faultCause x site = some cause) :
      (held : w ∈ g.lookup r x.address) (serves : w.serves x = some page)
      (kept : !w.settled.contains site || p.allows .nestedFaultKeepsPage) :
      (leaf : (w.next cpu r x.address e).result = .page now) :
      (leaf : (w.next cpu r x.address e).result = .page page) (clean : page.dirty = false)
      (must : g.mustWrite cpu r la acc w e)
      (needed : x ∈ g.nestedAccesses cpu r q)
      (oldHeld : old ∈ g.lookup r x.address) (oldReached : old.result = .page page)
      (on : NestedWalk.root r = some root) (wide : root.covers x.address = false) :
      (outside : table.holdsNested isRam r = false) :
      (placed : e' ∈ g.places r e) (passed : a.isPageFault = false) :
      (placed : e' ∈ g.placesOf r (g.nestedAccesses cpu r (.linear la acc)) e) :
      (reads : v.serves (.ofTable r a (marks := false) writeBackType) = some page)
      (refused : g.faultCause r (w.next cpu r x.address e) x site = some cause) :
      (refused : v.faultCause (.ofTable r a (marks := true) writeBackType)
      (second : Resolve p cpu isRam r g (q.site r x.target.address) x.target e a)
      (used : x ∈ g.uses cpu r q) (dirty : SetNestedDirty p cpu r g x e g') : SetDirty q true e g'
      (used : x ∈ g.uses cpu r q) (table : x.purpose.isTable)
      (v : NestedWalk) (page : Page) (a : PAddr) (cause : NestedFaultCause)
      (valid : !(w.next cpu r a e).failed || p.allows .earlyWalkFault) :
      (valid : (w.next cpu r a e).failed = false) (above : g.accessesBelow r w)
      Fill (Tlb.markEvent (w.entry table a) e w.owner.setAccessed)
      Fill (Tlb.read (faults := false) (w.entry table a) e) (g.add (w.next cpu r a e))
      Fill e' (g.setWalks r t)
      readable := true, writable := true, executable := true, user := true })
      Resolve (some (Tlb.read (!site.code) (w.entry table x.address) e))
      Resolve none (NestedWalk.beyond x)
      Resolve none (w.address page isRam r x)
      Resolve none (w.fault x .logFull)
      Resolve none (w.fault x .misplaced)
      Resolve none (w.fault x cause)
      SetDirty (.linear la acc) false e' (g.setWalks r t)
      SetDirty (.linear la acc) false e' (g.setWalks r t)
      SetNestedDirty (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty)
      SetNestedDirty (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty)
      Translate (.linear la acc)
      Translate (.linear la acc) e' (.pageFault cause) (g.setWalks r t)
      w.level != .pt && (w.serves x).isSome && w.endsOn r.apicPage x.address
      {t : Tlb} (first : Tlb.Translate p cpu isRam r la acc (g.walks r) e (.pageFault cause) t)
    (g.lookup r x.address).any fun w =>
    (site : GuestUse) (x : GuestAccess) in
    allowedBut x (if x.purpose.isPage then .apicPage else .misplaced)
    site.linear.any fun page =>
    { target := x, cause := cause, shadow := false, suppressVe := none
  (x.purpose == .largePage && r.onApicAccessPage x.address) ||
  .pageFault (.nested
  /-- A large page may also reach the APIC-access page. SDM 3C 32.4.5. -/
  /-- The second table refuses the write of a flag to the guest's table. -/
  /-- The walk that sets flags may cut a table's address that is too wide for EPT, which is not
  else .unmodelled
  else if !r.cr0.cd && x.type == writeBackType && isRam x.address then .ok x.address
  if r.onApicAccessPage x.address && x.purpose != .largePage then
  modelled. -/
  r.usesEpt && x.purpose.isTable && (g.lookup r x.address).isEmpty &&
  | apart (old w : NestedWalk) (table : PhysFrame) (page now : Page) (e : PageEntry)
  | apart {la : Bits 64} {acc : Access} {e e' : MemEvent} {t : Tlb}
  | beyond (root : NestedWalk)
  | extend (w : NestedWalk) (table : PhysFrame) (a : PAddr) (e : PageEntry)
  | fault (w : NestedWalk) (table : PhysFrame) (e : PageEntry) (cause : NestedFaultCause)
  | guest {e e' : MemEvent} {t : Tlb}
  | guest {la : Bits 64} {acc : Access} {e e' : MemEvent} {a : Translation} {t : Tlb}
  | hit (w : NestedWalk) (page : Page)
  | largeApic (reaches : g.largeOnApic r x) : Resolve none (allowedBut x .apicPage)
  | logFull (w : NestedWalk)
  | mark (w : NestedWalk) (table : PhysFrame) (page : Page) (e : PageEntry)
  | markRefused {la : Bits 64} {acc : Access} (w : Walk) (table : PhysFrame) (e : PageEntry)
  | misplacedTable (w : NestedWalk) (table : PhysFrame)
  | nested {q : Lookup} {e : MemEvent} {g' : GuestTlb} (x : GuestAccess)
  | nested {q : Lookup} {e : Option MemEvent} {a : Translation} (x : NestedAccess)
  | pageFault {la : Bits 64} {acc : Access} {e e' : Option MemEvent} {cause : PageFaultCause}
  | setAccessed (w : NestedWalk) (table : PhysFrame) (a : PAddr) (e : PageEntry)
  | stale (w : NestedWalk) (cause : NestedFaultCause)
  | tableDirty {e : MemEvent} {g' : GuestTlb} (q : Lookup) (x : GuestAccess)
  | unnested (off : NestedWalk.root r = none) : Resolve none (unnestedAddress isRam r x)
  | wideTable (marks : g.marksBeyond r site x) : Resolve none .unmodelled
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The paging rules for guests. -/
/-- A page found earlier lacks a flag, and the path now leads through a table whose address is too
/-- Answers of the second table. -/
/-- Answers to a lookup: a fault in the guest's own tables, or an answer of the second table.
/-- Dirty flags set while a write waits for its translation, in the second table if `nested`. -/
/-- Marking a page of the second table dirty, in a step before the write. `apart` is the race of
/-- The answer without a second table. A large page may miss the APIC-access page, and no table may
/-- What the walker may do at any time while the guest runs. -/
@[expose] public section
def allowedBut (x : GuestAccess) (cause : NestedFaultCause) : Translation :=
def largeOnApic (r : Paging) (g : GuestTlb) (x : GuestAccess) : Bool :=
def marksBeyond (r : Paging) (g : GuestTlb) (site : GuestUse) (x : GuestAccess) : Bool :=
def unnestedAddress (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) : Translation :=
end GuestTlb
end X86
inductive Fill : MemEvent → GuestTlb → Prop
inductive Resolve : Option MemEvent → Translation → Prop
inductive SetDirty : Lookup → (nested : Bool) → MemEvent → GuestTlb → Prop
inductive SetNestedDirty : MemEvent → GuestTlb → Prop
inductive Translate : Lookup → Option MemEvent → Translation → GuestTlb → Prop
lie on it. SDM 3C 32.4.5 and 32.4.6.2. -/
module
namespace GuestTlb
namespace X86
public import X86.Machine.Guest.GuestTlb
SDM 3A 5.8, first note (3C 31.3.5 has the same flags); the write does not go through. -/
SDM 3C 31.3.3.3, APM 2 15.25.6. -/
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb)
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb) in
variable (p : Profile) (cpu : CpuModel) (r : Paging) (g : GuestTlb) (x : GuestAccess) in
variable (p : Profile) (cpu : CpuModel) (r : Paging) (g : GuestTlb) in
variable (p : Profile) (cpu : CpuModel) (r : Paging) (g : GuestTlb) in
wide for EPT: not even the root covers it. -/
