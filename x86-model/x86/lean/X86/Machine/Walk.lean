































































      && page.base ≤ᵇ a && a <ᵇ page.base + 2 ^ w.level.shift
      if acc.isShadow then w.permissions.denyShadow page.dirty acc else w.permissions.deny r acc
    && (disabled.bit 0 || (checksWrite r acc && disabled.bit 1))
    && (w.pcid == r.pcid || (w.faultCause r acc).isSome)
    && addresses.all (·.any fun la => translatable r la && w.tag == tagOf r la w.shift)
    (leaf.toPhysFrame.retyped r).map fun frame => .page { leaf with toPhysFrame := frame }
    accessed := g.accessed && e.accessed, writableAbove := g.writable }
    Bool :=
    dropped := [], stale := false, failures := [] }
    dropped := [], stale := false, failures := w.failures }
    else if denied then some .permissions
    else none
    executable := g.executable && !e.noExecute
    global := e.global && r.cr4.pge, writable := e.writable, dirty := e.dirty, key := e.key }
    if w.permissions.keyDenies page.key r acc then some .protectionKey
    let denied :=
    level := (x.follow cpu r w.level).1, result := (x.follow cpu r w.level).2
    PageLevel × WalkResult :=
    permissions := ⟨true, true, true, true, true⟩
    result := .table (.typed r (topTable r) r.rootType)
    w.current r && w.permissions.executable
    | _, _ => (level, .page (e.page r level))
    | some lower, false => (lower, .table (.typed r (e.frame 12) e.tableType))
    || (!r.efer.lma && e.field 52 11 != 0)
    || ((level == .pml4 || level == .pml5) && e.global && cpu.hasQuirk .topLevelGlobalReserved)
    || (acc.isFetch && !g.executable)
    || (checksWrite r acc && !g.writable)
    || (e.noExecute && !r.efer.nxe)
    || (level != .pt && e.large && (!level.allowsLarge cpu || e.frame 13 != e.frame level.shift))
    || (level == .paePdpt && e &&& pdpteReserved != 0#64)
  !w.pinned r && w.covers r la && w.keeps (part r la acc)
  (if acc.isUser then !g.user else g.user && guardsUserPages r acc)
  (if g.user then r.cr4.pke else r.cr4.pks) && r.efer.lma && !acc.isFetch
  (if w.global then f.globals else f.pcid.all (· == w.pcid))
  (writable user executable accessed : Bool)
  /-- A shootdown has dropped it, yet it may be used until the shootdown ends. -/
  /-- An index into the PAT register. -/
  /-- Holds of every entry but the last. -/
  /-- Selects two bits of PKRU or PKRS that can deny access. -/
  /-- Shared by all address spaces. -/
  /-- The address space it was made in. -/
  /-- The index named ordinary cached memory when the frame was found. -/
  /-- The level of the table found, or else of the last table read. -/
  /-- The page's own entry allows writes, whatever the entries above it say. -/
  /-- The parts for which a lookup failed while it, or a walk above it, was held. -/
  /-- The parts that page faults have dropped. -/
  base : PAddr
  Bits.field la shift ((if r.efer.lma then r.cr4.linearBits else 32) - shift)
  code : Bool
  deriving DecidableEq
  dirty : Bool
  dropped : List PagePart
  e.frame cpu.physBits != 0
  e.large && (r.cr4.pse || !level.is32)
  else if e.hasReservedBit cpu r level then (level, .failed (reserved := true))
  else if r.cr4.pae then .paePdpt else .pd32
  else match level.below, e.isLarge r level with
  else { root r with tag := k, result := .failed (reserved := false) }
  failures : List PagePart
  g.user != acc.isUser || g.writable || !g.writableAbove || !dirty
  global : Bool
  if !e.present then (level, .failed (reserved := false))
  if acc.isFetch then r.cr4.smep else r.cr4.smap && acc.privilege != .supervisor (ac := true)
  if e.present
  if f.writeBack && !now.writeBack then some now else none
  if level == .paePdpt then g else
  if level.is32 then e.reserved32 cpu r level else
  if page.writeBack && isRam a then .ok a else .unmodelled
  if r.efer.lma then (if r.cr4.la57 then .pml5 else .pml4)
  if r.efer.lma then canonicalAt r.cr4.linearBits la else la >>> 32 == 0#64
  key : Bits 4
  let a := w.target page la
  let disabled := Bits.lane (if g.user then r.pkru else r.pkrs) 2 key.toNat
  let now := typed r f.base f.type
  let now := { w with permissions.executable := w.permissions.executable || !r.efer.nxe }
  let width := if cpu.has .pse36 then cpu.physBits else 32
  let x := e.trim w.level
  level : PageLevel
  level == .pd32 && e.isLarge r level && (e.bit 21 || 2 ^ width ≤ᵇ e.pageBase level)
  List.range' (w.entryAddress table la) w.level.entryBytes
  match topLevel r with
  match v, w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result with
  match w.result.retyped r with
  number : Nat
  page.base + Bits.field la 0 w.level.shift
  pcid : Bits 12
  permissions : Permissions
  r.usesPae && w.shift == PageLevel.paePdpt.shift && !r.usesNpt
  result : WalkResult
  stale : Bool
  table.base + w.level.entryBytes * Bits.field la w.level.shift w.level.indexBits
  tag : Nat
  then { root r with level := .pd, tag := k, result := .table (.typed r (e.frame 12) e.tableType) }
  type : Nat
  w.current r && w.tag == tagOf r la w.shift
  w.permissions.accessed && (w.faultCause r acc).isNone
  writable : Bool
  writableAbove : Bool
  writeBack : Bool
  { base := base, type := type, writeBack := !r.cr0.cd && Bits.lane r.pat 8 type == writeBackType }
  { pcid := r.pcid, level := topLevel r, tag := 0
  { pcid := w.pcid, tag := tagOf r la w.level.shift, permissions := w.permissions.meet x w.level
  { toPhysFrame := .typed r (e.pageBase level) (e.pageType level)
  { writable := g.writable && e.writable, user := g.user && e.user
  | .dropAll, _ => true
  | .dropAllButGlobal, _ => !w.global
  | .dropFailedWalks, _ => w.failed || !w.permissions.accessed
  | .dropPdptes => w.pinned r
  | .dropPdptes, _ | .addPdptes _, _ | .newControls, _ | .invept _, _ | .vmEntry, _
  | .failed _ => none
  | .failed _ => true
  | .failed reserved => some (if reserved then .reservedBit else .notPresent)
  | .flush f, .page _ => w.among r f f.pages && (f.widePages || w.level != .pd32)
  | .flush f, _ => w.among r f f.tables
  | .invlpg la, .page _ => w.covers r la
  | .invlpg la, _ => if r.efer.tce then w.covers r la else w.pcid == r.pcid
  | .invpcidAddress pcid la, _ => !w.global && w.pcid == pcid && w.tag == tagOf r la w.shift
  | .invpcidContext pcid, _ => !w.global && w.pcid == pcid
  | .paePdpt => r.cr3.toBits.field 5 27 * 32
  | .page _ => some { w with dropped := x :: w.dropped }
  | .page _ => some { w with stale := true }
  | .page leaf =>
  | .page page =>
  | .page page =>
  | .page page => page.global
  | .pd => true
  | .pd32 => r.cr3.frame.field 0 20 * pageBytes
  | .pdpt => cpu.has .page1gb
  | .settle _, _ | .faulted _ _, _ => false
  | .table _ => none
  | .table _ => w.level.shift + w.level.indexBits
  | .table frame => (frame.retyped r).map .table
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => none
  | _ => none
  | _ => r.cr3.frame.toNat * pageBytes
  | _ => w.level.shift
  | failed (reserved : Bool)
  | none => if w.permissions.executable || r.efer.nxe then none else some now
  | page (page : Page)
  | some x => some { now with result := x }
  | table (frame : PhysFrame)
  | v => !w.pinned r && w.matchedBy r v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Caching and invalidation -/
/-! ## Memory types -/
/-! ## Partial lookups -/
/-! ## Reading one entry -/
/-! ## Rights -/
/-! ## Walking -/
/-! ## What a walk answers -/
/-! Paging maps linear (virtual) addresses to physical ones through a radix tree in memory. CR3
/-- A 4 KiB piece of a page, for fetches or for data. Each may be cached on its own. -/
/-- A copy of a `paePdpt` entry, present or not. It may last until CR3 is loaded, and may also be
/-- A copy that follows the current EFER.NXE and PAT register, if they make the walk executable
/-- A page fault concerns the unpinned walks for its address that keep the part, but not a global
/-- A shadow-stack page is dirty, and read-only by its last entry alone. -/
/-- Besides the page at `la`, INVLPG matches the current PCID's walks that did not reach a page, or
/-- Bits 1, 2, 5 to 8 and 63. SDM 3A 5.4.1. -/
/-- Code at physical address `a` could be fetched through this walk, at some privilege level. The
/-- Each field is true if it holds of every entry read so far. -/
/-- Looks the index up in the PAT register. SDM 3A 14.12. -/
/-- The address of the next entry to read for `la`. -/
/-- The entry sets a bit that must be zero. In the 8-byte entry of a large page, these include the
/-- The paging mode can translate the address. -/
/-- The PAT value for ordinary cached memory. -/
/-- The same frame, if its index no longer names ordinary cached memory. -/
/-- The walk covers `2 ^ shift` bytes. -/
/-- The walk for top entry `k`, which was checked when it was loaded. -/
/-- The walk is in a context that `f` names, and covers one of the addresses. -/
/-- The walk that has read nothing. -/
/-- What is known about the addresses whose upper bits equal `tag`. -/
/-- What is left without one part. Only pages are cached in parts. -/
/-- What stays of a dropped walk until the shootdown ends. -/
/-- Where an entry of a table at `level` leads. -/
/-- Whether the kernel is barred from user pages. -/
/-- Why the walk refuses the access, if it does. -/
@[expose] public section
abbrev pdpteReserved : PageEntry := 0x80000000000001E6#64
abbrev writeBackType : Byte := 6#8
bits from 13 up to the start of its address. -/
by one entry. SDM 3A 5.3 to 5.7, APM 2 5.2 to 5.6. -/
def address (w : Walk) (page : Page) (isRam : PAddr → Bool) (la : Bits 64) : Translation :=
def among (w : Walk) (r : Paging) (f : TlbFlush) (addresses : Option (List (Bits 64))) : Bool :=
def checksWrite (r : Paging) (acc : Access) : Bool := acc.stores && (acc.isUser || r.cr0.wp)
def covers (w : Walk) (r : Paging) (la : Bits 64) : Bool :=
def current (w : Walk) (r : Paging) : Bool := w.global || w.pcid == r.pcid
def droppedBy (w : Walk) (r : Paging) : TlbOp → Bool
def entry (w : Walk) (table : PhysFrame) (la : Bits 64) : Loc :=
def entryAddress (w : Walk) (table : PhysFrame) (la : Bits 64) : PAddr :=
def executes (w : Walk) (r : Paging) (a : PAddr) : Bool :=
def failed (w : Walk) : Bool :=
def faultCause (w : Walk) (r : Paging) (acc : Access) : Option PageFaultCause :=
def faultedBy (w : Walk) (r : Paging) (la : Bits 64) (acc : Access) : Bool :=
def global (w : Walk) : Bool :=
def guardsUserPages (r : Paging) (acc : Access) : Bool :=
def keeps (w : Walk) (x : PagePart) : Bool := !w.dropped.contains x
def lingering (w : Walk) : Option Walk :=
def matchedBy (w : Walk) (r : Paging) (v : TlbOp) : Bool :=
def next (w : Walk) (cpu : CpuModel) (r : Paging) (la : Bits 64) (e : PageEntry) : Walk :=
def ofPdpte (r : Paging) (e : PageEntry) (k : Nat) : Walk :=
def PageEntry.follow (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) :
def PageEntry.hasReservedBit (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) :
def PageEntry.isLarge (e : PageEntry) (r : Paging) (level : PageLevel) : Bool :=
def PageEntry.page (e : PageEntry) (r : Paging) (level : PageLevel) : Page :=
def PageEntry.reserved32 (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) : Bool :=
def PageLevel.allowsLarge (cpu : CpuModel) : PageLevel → Bool
def part (r : Paging) (la : Bits 64) (acc : Access) : PagePart := ⟨tagOf r la 12, acc.isFetch⟩
def Permissions.deny (g : Permissions) (r : Paging) (acc : Access) : Bool :=
def Permissions.denyShadow (g : Permissions) (dirty : Bool) (acc : Access) : Bool :=
def Permissions.keyDenies (g : Permissions) (key : Bits 4) (r : Paging) (acc : Access) : Bool :=
def Permissions.meet (g : Permissions) (e : PageEntry) (level : PageLevel) : Permissions :=
def permits (w : Walk) (r : Paging) (acc : Access) : Bool :=
def PhysFrame.retyped (f : PhysFrame) (r : Paging) : Option PhysFrame :=
def PhysFrame.typed (r : Paging) (base : PAddr) (type : Nat) : PhysFrame :=
def pinned (w : Walk) (r : Paging) : Bool :=
def reread (w : Walk) (r : Paging) : Option Walk :=
def root (r : Paging) : Walk :=
def shift (w : Walk) : Nat :=
def tagOf (r : Paging) (la : Bits 64) (shift : Nat) : Nat :=
def target (w : Walk) (page : Page) (la : Bits 64) : PAddr :=
def topLevel (r : Paging) : PageLevel :=
def topTable (r : Paging) : PAddr :=
def translatable (r : Paging) (la : Bits 64) : Bool :=
def WalkResult.retyped (r : Paging) : WalkResult → Option WalkResult
def without (w : Walk) (x : PagePart) : Option Walk :=
end Walk
end X86
entries need not be marked accessed yet. -/
gives the next table or a page, with rights. A `Walk` is a partial lookup, and `next` extends it
inductive WalkResult
module
namespace Walk
namespace X86
or its memory no longer write-back. SDM 3A 5.9.3 and 5.10.2.2. -/
page from another context that allows the access. -/
points at the root; most tables have 512 eight-byte entries, indexed by nine address bits. An entry
public import X86.Config.Quirk
public import X86.Machine.PageEntry
public import X86.State.Paging
public import X86.State.Translation
read again at any time. SDM 3A 5.4.1, APM 2 5.5.3 and 15.25.10. -/
structure Page extends PhysFrame where
structure PagePart where
structure Permissions where
structure PhysFrame where
structure Walk where
with AMD's EFER.TCE only those for `la`. SDM 3A 5.10.4.1, APM 2 5.5.3. -/
