










































        || w.allowsFetch (userPage := false) (userMode := false))
      && f.pages.isNone && f.tables.isNone && f.pcid.isNone
      && page.base ≤ᵇ a && a <ᵇ page.base + 2 ^ w.level.shift
      executable := w.permissions.executable, user := w.permissions.user })
      leaf && w.last.noExecute && !w.last.user
      let leaf := w.level == .pt || (w.last.large && [.pd, .pdpt].contains w.level)
      readable := false, writable := false, executable := false, user := false })
      readable := w.readable, writable := w.permissions.writable
    ((w.readerAsid == r.asid && r.asid != 0#32) || r.space.any (·.sharesMisses)))
    (w.permissions.writable || !x.access.stores || (x.purpose.isTable && w.takesFlags))
    apicPage := none }
    else e.follow cpu (host.view r) w.level
    else none
    f.asids.has asid && f.nested == .bothTables && f.globals
    if (w.allowsFetch (userPage := true) (userMode := true)
    if e.setsReservedAddress cpu then (w.level, .failed (reserved := true))
    if w.permissions.accessed && w.allows x && (page.dirty || !x.access.stores) then some page
    let w := Walk.root { s.host.view r with cr3 := .ofBits cr3 }
    level := (w.follow cpu r x).1, result := (w.follow cpu r x).2 }
    PageLevel × WalkResult :=
    readable := true, result := found, last := 0#64, settled := [], readerAsid := 0#32
    readable := w.readable && w.owner.readable x, settled := w.settled
    readerAsid := r.asid, apicPage := r.apicPage
    start (.ept root c) (if c.fiveLevels then .pml5 else .pml4) (.table ⟨root, 0, c.writeBack⟩)
    start (.npt s.asid c s.host) w.level w.result
    then some (w.tag * 2 ^ w.level.shift + (a - page.base)) else none
    Translation :=
    w.fault x (if w.apicPage == r.apicPage then .apicPage else .misplaced)
    w.permissions.executable && w.allowsRead && !(c.gmet && w.permissions.user && !userMode)
    w.readable && w.permissions.writableAbove && w.shadow
    { target := x, cause := .notPresent, shadow := false, suppressVe := none
    { target := x, cause := cause, shadow := w.shadow, suppressVe := some w.last.msb
    | .ept _ _ => EptEntry.shadowStack w.last
    | .ept _ _ => false
    | .npt _ _ _ =>
    | .npt _ c _ => c.rogpt && x.purpose.isTable && w.allowsRead
  .pageFault (.nested
  .pageFault (.nested
  /-- The guest that read the last entry, and the page of its interrupt controller. -/
  /-- The last entry read. -/
  /-- The uses that have exited since the first entry was read. -/
  apicPage : Option ApicPage
  else .unmodelled
  else if !isRam a then .unmodelled
  else if !r.cr0.cd && page.writeBack && (x.type == writeBackType || w.ignoresPat) then .ok a
  else if [r.apicPage, w.apicPage].any (·.any (·.redirects x)) then
  else if x.access.isShadow && !x.access.isUser && w.checksShadow then
  else w.allowsRead &&
  if r.onApicAccessPage a && !w.missesApic r then w.fault x .apicPage
  if w.covers (site.frame * pageBytes) then { w with settled := site :: w.settled } else w
  if w.owner == o || w.owner.withoutAccessedDirty != o then w else
  if w.settled.contains site then none else
  if x.access.isFetch then w.allowsFetch (userPage x.purpose) x.access.isUser
  last : PageEntry
  let a := w.target page x.address
  let x := e.trim w.level
  level : PageLevel
  List.range' (w.entryAddress table a) w.level.entryBytes
  match v, w.owner with
  match w.owner with
  match w.owner with
  match w.owner with
  match w.owner with
  match w.owner with
  match w.owner with
  match w.owner with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  owner : NestedOwner
  permissions : Permissions
  readable : Bool
  readerAsid : Bits 32
  result : WalkResult
  settled : List GuestUse
  table.base + w.level.entryBytes * (a / 2 ^ w.level.shift % 2 ^ w.level.indexBits)
  tag : Nat
  w.checksShadow && match w.owner with
  w.level != .pt || (w.apicPage != r.apicPage &&
  w.permits x || match w.owner with
  x.purpose.isTable && w.level == .pt && w.endsOn w.apicPage x.address
  { owner := owner, level := level, tag := 0, permissions := ⟨true, true, true, true, true⟩
  { owner := w.owner, tag := a / 2 ^ w.level.shift, permissions := w.meet x, last := x
  { w with permissions.accessed := true }
  { w.accessed with result := .page { page with dirty := true } }
  | .dropFailedWalks, _ => w.failed || !w.permissions.accessed
  | .ept _ _ => EptEntry.ignoresPat w.last
  | .ept _ _ => w.readable
  | .ept _ c => c.follow cpu w.level e
  | .ept _ c => c.meet e w.permissions
  | .ept _ c => c.shadowStacks
  | .ept _ c => if c.modeBased && userPage then w.permissions.user else w.permissions.executable
  | .ept _ c => w.permissions.writableAbove && c.takesFlags w.level w.last
  | .ept root c =>
  | .failed _ => false
  | .failed _ => true
  | .failed reserved => some (if reserved then .misconfigured else .notPresent)
  | .flush f, .npt asid _ _ =>
  | .invept root, .ept own _ => root.all (· == own)
  | .largePage | .table | .direct => true
  | .npt _ _ _ => false
  | .npt _ _ _ => false
  | .npt _ _ _ => w.permissions.meet e w.level
  | .npt _ _ host =>
  | .npt _ c _ =>
  | .npt _ c _ => c.sss
  | .npt _ c _ => w.permissions.user || c.gmet || c.sss
  | .npt cr3 c =>
  | .page _ => if w.allows x then none else some (if w.permits x then .apicPage else .permissions)
  | .page page =>
  | .page page =>
  | .page page => (w.owner.isEpt && !w.permissions.accessed) || (x.access.stores && !page.dirty)
  | .page page => apic == some (.host (w.target page a / pageBytes))
  | .page page => { w.dirtied page with owner := o }
  | .page user _ _ => user
  | .table _ => none
  | .table _ => w.level.shift + w.level.indexBits
  | .table _ => w.owner.isEpt && !w.permissions.accessed
  | _ => false
  | _ => false
  | _ => none
  | _ => none
  | _ => w.level.shift
  | _ => { w with owner := o }
  | _, _ => false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Lookups in the second page table. AMD's has the format of the host's page tables; Intel's has
/-- A guest's table on a small APIC-access page is never read. SDM 3C 32.4.6.1. -/
/-- A violation does not recur (SDM 3C 31.4.3.4), yet what the walk allows may still be cached. -/
/-- AMD needs the user bit, unless GMET or SSS gives it another meaning. -/
/-- An address too wide for the table. SDM 3C 31.3.2. -/
/-- File the walk under `o` if that only turns EPT's flags off, which needs no flush.
/-- Only a flush that spares nothing of the guest is sure to reach the second table.
/-- SDM 3C 31.3.3.2, APM 2 15.25.7, 15.25.13 and 15.25.14. -/
/-- The access may mark the page dirty. Under ROGPT that holds for a guest's table even if it is
/-- The answer for a page that the walk `serves`. Large pages and older walks miss Intel's
/-- The guest-physical address through which code at `a` could be fetched, by the guest's user code
/-- The page that the walk lets the access use now. -/
/-- The walk that has read nothing, if there is a second table. -/
/-- What is known about the guest-physical addresses whose upper bits equal `tag`. -/
@[expose] public section
APIC-access page. SDM 3C 31.3.7.2 and 32.4.5, APM 2 15.25.8, AMD erratum 1308. -/
def accessed (w : NestedWalk) : NestedWalk :=
def address (w : NestedWalk) (page : Page) (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) :
def adopted (w : NestedWalk) (o : NestedOwner) : NestedWalk :=
def allows (w : NestedWalk) (x : GuestAccess) : Bool := w.permits x && !w.tableOnApic x
def allowsFetch (w : NestedWalk) (userPage userMode : Bool) : Bool :=
def allowsRead (w : NestedWalk) : Bool :=
def beyond (x : GuestAccess) : Translation :=
def checksShadow (w : NestedWalk) : Bool :=
def covers (w : NestedWalk) (a : PAddr) : Bool := w.tag == a / 2 ^ w.shift
def dirtied (w : NestedWalk) (page : Page) : NestedWalk :=
def droppedBy (w : NestedWalk) (v : TlbOp) : Bool :=
def endsOn (w : NestedWalk) (apic : Option ApicPage) (a : PAddr) : Bool :=
def entry (w : NestedWalk) (table : PhysFrame) (a : PAddr) : Loc :=
def entryAddress (w : NestedWalk) (table : PhysFrame) (a : PAddr) : PAddr :=
def failed (w : NestedWalk) : Bool :=
def fault (w : NestedWalk) (x : GuestAccess) (cause : NestedFaultCause) : Translation :=
def faultCause (w : NestedWalk) (x : GuestAccess) (site : GuestUse) : Option NestedFaultCause :=
def follow (w : NestedWalk) (cpu : CpuModel) (r : Paging) (e : PageEntry) :
def ignoresPat (w : NestedWalk) : Bool :=
def lacksFlag (w : NestedWalk) (x : GuestAccess) : Bool :=
def meet (w : NestedWalk) (e : PageEntry) : Permissions :=
def missesApic (w : NestedWalk) (r : Paging) : Bool :=
def next (w : NestedWalk) (cpu : CpuModel) (r : Paging) (a : PAddr) (e : PageEntry) : NestedWalk :=
def permits (w : NestedWalk) (x : GuestAccess) : Bool :=
def root (r : Paging) : Option NestedWalk := r.space.bind fun s => s.nested.map (rootOf r s)
def rootOf (r : Paging) (s : GuestSpace) : NestedPaging → NestedWalk
def serves (w : NestedWalk) (x : GuestAccess) : Option Page :=
def setsDirty (w : NestedWalk) (x : GuestAccess) : Bool :=
def settle (w : NestedWalk) (site : GuestUse) : NestedWalk :=
def shadow (w : NestedWalk) : Bool :=
def shift (w : NestedWalk) : Nat :=
def source (w : NestedWalk) (a : PAddr) : Option PAddr :=
def start (owner : NestedOwner) (level : PageLevel) (found : WalkResult) : NestedWalk :=
def tableOnApic (w : NestedWalk) (x : GuestAccess) : Bool :=
def takesFlags (w : NestedWalk) : Bool :=
def target (w : NestedWalk) (page : Page) (a : PAddr) : PAddr := page.base + a % 2 ^ w.level.shift
def userPage : GuestAccessKind → Bool
end NestedWalk
end X86
its own. SDM 3C 31.3, APM 2 15.25. -/
module
namespace NestedWalk
namespace X86
or its kernel. -/
public import X86.Machine.Guest.NestedEntry
read-only. -/
SDM 3C 31.4.3, APM 2 15.16.1. -/
SDM 3C 31.4.3.4. -/
structure NestedWalk where
