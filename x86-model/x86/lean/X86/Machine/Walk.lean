-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Paging
public import X86.Config.Quirk
public import X86.Machine.PageEntry
public import X86.State.Translation

/-! Paging maps linear (virtual) addresses to physical ones through a radix tree in memory. CR3
points at the root; most tables have 512 eight-byte entries, indexed by nine address bits. An entry
gives the next table or a page, with rights. A `Walk` is a partial lookup, and `next` extends it
by one entry. SDM 3A 5.3 to 5.7, APM 2 5.2 to 5.6. -/

@[expose] public section
namespace X86

/-! ## Partial lookups -/

/-- Each field is true if it holds of every entry read so far. -/
structure Permissions where
  (writable user executable accessed : Bool)
  /-- Holds of every entry but the last. -/
  writableAbove : Bool

structure PhysFrame where
  base : PAddr
  /-- An index into the PAT register. -/
  type : Nat
  /-- The index named ordinary cached memory when the frame was found. -/
  writeBack : Bool

structure Page extends PhysFrame where
  /-- Shared by all address spaces. -/
  global : Bool
  /-- The page's own entry allows writes, whatever the entries above it say. -/
  writable : Bool
  dirty : Bool
  /-- Selects two bits of PKRU or PKRS that can deny access. -/
  key : Bits 4

inductive WalkResult
  | table (frame : PhysFrame)
  | page (page : Page)
  | failed (reserved : Bool)

/-- A 4 KiB piece of a page, for fetches or for data. Each may be cached on its own. -/
structure PagePart where
  number : Nat
  code : Bool
  deriving DecidableEq

/-- What is known about the addresses whose upper bits equal `tag`. -/
structure Walk where
  /-- The address space it was made in. -/
  pcid : Bits 12
  /-- The level of the table found, or else of the last table read. -/
  level : PageLevel
  tag : Nat
  permissions : Permissions
  result : WalkResult
  /-- The parts that page faults have dropped. -/
  dropped : List PagePart
  /-- A shootdown has dropped it, yet it may be used until the shootdown ends. -/
  stale : Bool
  /-- The parts for which a lookup failed while it, or a walk above it, was held. -/
  failures : List PagePart

/-! ## Rights -/

def Permissions.meet (g : Permissions) (e : PageEntry) (level : PageLevel) : Permissions :=
  if level == .paePdpt then g else
  { writable := g.writable && e.writable, user := g.user && e.user
    executable := g.executable && !e.noExecute
    accessed := g.accessed && e.accessed, writableAbove := g.writable }

def checksWrite (r : Paging) (acc : Access) : Bool := acc.stores && (acc.isUser || r.cr0.wp)

/-- Whether the kernel is barred from user pages. -/
def guardsUserPages (r : Paging) (acc : Access) : Bool :=
  if acc.isFetch then r.cr4.smep else r.cr4.smap && acc.privilege != .supervisor (ac := true)

def Permissions.deny (g : Permissions) (r : Paging) (acc : Access) : Bool :=
  (if acc.isUser then !g.user else g.user && guardsUserPages r acc)
    || (checksWrite r acc && !g.writable)
    || (acc.isFetch && !g.executable)

/-- A shadow-stack page is dirty, and read-only by its last entry alone. -/
def Permissions.denyShadow (g : Permissions) (dirty : Bool) (acc : Access) : Bool :=
  g.user != acc.isUser || g.writable || !g.writableAbove || !dirty

def Permissions.keyDenies (g : Permissions) (key : Bits 4) (r : Paging) (acc : Access) : Bool :=
  let disabled := Bits.lane (if g.user then r.pkru else r.pkrs) 2 key.toNat
  (if g.user then r.cr4.pke else r.cr4.pks) && r.efer.lma && !acc.isFetch
    && (disabled.bit 0 || (checksWrite r acc && disabled.bit 1))

/-! ## Memory types -/

/-- The PAT value for ordinary cached memory. -/
abbrev writeBackType : Byte := 6#8

/-- Looks the index up in the PAT register. SDM 3A 14.12. -/
def PhysFrame.typed (r : Paging) (base : PAddr) (type : Nat) : PhysFrame :=
  { base := base, type := type, writeBack := !r.cr0.cd && Bits.lane r.pat 8 type == writeBackType }

/-- The same frame, if its index no longer names ordinary cached memory. -/
def PhysFrame.retyped (f : PhysFrame) (r : Paging) : Option PhysFrame :=
  let now := typed r f.base f.type
  if f.writeBack && !now.writeBack then some now else none

def WalkResult.retyped (r : Paging) : WalkResult → Option WalkResult
  | .table frame => (frame.retyped r).map .table
  | .page leaf =>
    (leaf.toPhysFrame.retyped r).map fun frame => .page { leaf with toPhysFrame := frame }
  | .failed _ => none

/-! ## Reading one entry -/

def PageLevel.allowsLarge (cpu : CpuModel) : PageLevel → Bool
  | .pd => true
  | .pdpt => cpu.has .page1gb
  | _ => false

def PageEntry.isLarge (e : PageEntry) (r : Paging) (level : PageLevel) : Bool :=
  e.large && (r.cr4.pse || !level.is32)

def PageEntry.reserved32 (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) : Bool :=
  let width := if cpu.has .pse36 then cpu.physBits else 32
  level == .pd32 && e.isLarge r level && (e.bit 21 || 2 ^ width ≤ᵇ e.pageBase level)

/-- Bits 1, 2, 5 to 8 and 63. SDM 3A 5.4.1. -/
abbrev pdpteReserved : PageEntry := 0x80000000000001E6#64

/-- The entry sets a bit that must be zero. In the 8-byte entry of a large page, these include the
bits from 13 up to the start of its address. -/
def PageEntry.hasReservedBit (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) :
    Bool :=
  if level.is32 then e.reserved32 cpu r level else
  e.frame cpu.physBits != 0
    || (!r.efer.lma && e.field 52 11 != 0)
    || (level == .paePdpt && e &&& pdpteReserved != 0#64)
    || (e.noExecute && !r.efer.nxe)
    || (level != .pt && e.large && (!level.allowsLarge cpu || e.frame 13 != e.frame level.shift))
    || ((level == .pml4 || level == .pml5) && e.global && cpu.hasQuirk .topLevelGlobalReserved)

def PageEntry.page (e : PageEntry) (r : Paging) (level : PageLevel) : Page :=
  { toPhysFrame := .typed r (e.pageBase level) (e.pageType level)
    global := e.global && r.cr4.pge, writable := e.writable, dirty := e.dirty, key := e.key }

/-- Where an entry of a table at `level` leads. -/
def PageEntry.follow (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) :
    PageLevel × WalkResult :=
  if !e.present then (level, .failed (reserved := false))
  else if e.hasReservedBit cpu r level then (level, .failed (reserved := true))
  else match level.below, e.isLarge r level with
    | some lower, false => (lower, .table (.typed r (e.frame 12) e.tableType))
    | _, _ => (level, .page (e.page r level))

namespace Walk

/-! ## Walking -/

