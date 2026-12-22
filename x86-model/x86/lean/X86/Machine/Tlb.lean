

























        (.pageFault cause) (t.noteFault r la acc)
        (last.address page isRam la) (last :: t)
        (t.afterSetDirty old page w.level now)
        (w.next cpu r la e.setAccessed :: t)
      (above : w.permissions.accessed)
      (above : w.permissions.accessed) (leaf : (w.next cpu r la e).result = .page now)
      (allowed : p.allows (marking (w.next cpu r la e.setDirty) r acc))
      (allowed : p.allows .earlyWalkFault || w.level == .paePdpt)
      (allowed : p.allows .spuriousPageFault)
      (clear : (w.next cpu r la e).permissions.accessed = false) :
      (held : w ∈ t.lookup r la) (invalid : w.failed)
      (held : w ∈ t.lookup r la) (reached : w.result = .page page)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (held : w ∈ t.lookup r la) (valid : w.failed = false)
      (held : w ∈ t.lookup r other) (reached : w.result = .table table)
      (invalid : (w.next cpu r la e).failed) :
      (kept : old.keeps (Walk.part r la acc))
      (kept : w.keeps (Walk.part r la acc)) (permits : w.permits r acc)
      (kept : w.keeps (Walk.part r la acc)) (refused : w.faultCause r acc = some cause) :
      (marked : page.dirty || !acc.needsDirty || staysClean cpu page) :
      (marks : markable cpu r acc e) :
      (oldHeld : old ∈ t.lookup r la) (oldReached : old.result = .page page)
      (outside : (table.writeBack && isRam table.base) = false) :
      (permits : last.permits r acc) :
      (refused : (w.next cpu r la e).faultCause r acc = some cause) :
      (refused : w.faultCause r acc = some cause) :
      (step : last = w.next cpu r la e.setDirty) (leaf : last.result = .page page)
      (unmarked : (page.dirty && old.permissions.accessed) = false)
      (usable : acc.isFetch || w.pinned r)
      (valid : (w.next cpu r la e).failed = false)
      (valid : (w.next cpu r la e).failed = false) :
      (write : acc.needsDirty) (clear : e.dirty = false)
      (write : acc.needsDirty) (permits : (old.faultCause r acc).isNone)
      Fill (markEvent (w.entry table la) e PageEntry.setAccessed)
      Fill (read (faults := false) (w.entry table la) e) (w.next cpu r la e :: t)
      Fill (read (faults := false) (w.entry table la) e) (w.next cpu r la e :: t)
      if w.permissions.accessed && page.writeBack then some (w, w.target page la) else none
      SetDirty (markEvent (w.entry table la) e PageEntry.setDirty)
      Translate (some (markEvent (w.entry table la) e PageEntry.setDirty))
      Translate (some (read (!acc.isFetch) (w.entry table la) e))
      Translate none (.pageFault cause) (t.noteFault r la acc)
      Translate none (.pageFault cause) (t.noteFault r la acc)
      Translate none (w.address page isRam la) t
      Translate none .unmodelled t
    (acc : Access) (t : Tlb) in
    if w.faultedBy r la acc && w.failures.contains x then w.without x else some w
    if w.faultedBy r la acc then { w with failures := x :: w.failures.erase x } else w
    match w.result with
    match w.result with
    | .page page =>
    | .table table => some (w.entryAddress table la, w.level)
    | _ => none
    | _ => none
  (t.lookup r la).filterMap fun w =>
  (t.lookup r la).filterMap fun w =>
  .walkUpdate (loc.change e (f e))
  /-- A held table is not in write-back RAM. It may be on the path to any address, since `Fill` may
  /-- A held walk allows the access. -/
  /-- A held walk refuses the access, whatever the tables now say. -/
  /-- As `extend`, but the entry fails the walk and the failed walk is kept. It needs
  /-- As `stalePermissions`, for a held walk that failed. It refuses a fetch, or any access if the
  /-- The entry below a held table refuses the access. -/
  /-- The last entry is read and marked dirty in the step that answers a write. -/
  `earlyWalkFault` unless `w.level` is `.paePdpt`. -/
  cpu.hasQuirk .readOnlyStaysClean && (cpu.has .cetSs || cpu.has .cetIbt)
  e.writable || !(acc.stores && r.cr0.wp) || !sparesReadOnly cpu
  if !r.cr0.cd && isRam la.toNat then .ok la.toNat else .unmodelled
  if now.permits r acc then .dirtyMarkedApart else .refusingEntryMarked
  if old.level == level && page.base == marked.base && marked.writable
  if r.cr0.pg then (Walk.root r :: t).filter (·.covers r la) else []
  isRam a && (!r.cr0.pg || t.any (·.executes r a))
  let x := Walk.part r la acc
  let x := Walk.part r la acc
  read it. SDM 3A 5.10.3.1, APM 2 5.5.3. -/
  t.filterMap fun w =>
  t.map fun w =>
  then { old with result := .page { page with dirty := true } } :: t else t
  walk is `pinned`. -/
  | .addPdptes top => t ++ top.zipIdx.map fun x => .ofPdpte r x.1 x.2
  | .faulted la acc => t.afterFault r la acc
  | .newControls => t ++ t.filterMap (·.reread r)
  | dirty (old w : Walk) (table : PhysFrame) (page now : Page) (e : PageEntry)
  | extend (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
  | failEarly (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
  | fault (w : Walk) (table : PhysFrame) (e : PageEntry) (cause : PageFaultCause)
  | hit (w : Walk) (page : Page)
  | setAccessed (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
  | setDirty (w last : Walk) (table : PhysFrame) (page : Page) (e : PageEntry)
  | staleFailure (w : Walk) (cause : PageFaultCause)
  | stalePermissions (w : Walk) (cause : PageFaultCause)
  | tableOutsideRam (w : Walk) (table : PhysFrame) (other : Bits 64)
  | unpaged (off : r.cr0.pg = false) : Translate none (unpagedAddress isRam r la) t
  | v => t.filter fun w => !w.droppedBy r v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Held walks -/
/-! ## Walking and translating -/
/-! A processor remembers page lookups and may use them after the tables change, until software
/-- A cached walk lets code run at this address, or paging is off. -/
/-- A failed lookup is noted in the walks that it concerns. Only `afterFault` drops them for it. -/
/-- A page fault that is raised drops the walks that noted it (SDM 3A 5.10.4.1, APM 2 5.5.3). Chips
/-- An Intel processor with CET marks no read-only entry while CR0.WP is set. SDM 3A 5.8. -/
/-- Answers to a request to translate `la`. -/
/-- At any time and for any address, the walker may read the entry below a table it holds, or
/-- Finished walks for `la`, and the cacheable addresses to which they lead. -/
/-- On a processor that `sparesReadOnly`, a write that a clear CR0.WP lets through need not mark a
/-- The choice that allows marking dirty before the write, by whether the walk `now` through the
/-- The entries that a walk for `la` may read next, with their levels. -/
/-- The walk `old` counts as dirty if the marked entry maps the same page and is still writable. -/
/-- The walks usable for `la`. -/
/-- While a write waits for its translation, an entry for its address may be marked dirty.
@[expose] public section
abbrev Tlb := List Walk
def afterFault (t : Tlb) (r : Paging) (la : Bits 64) (acc : Access) : Tlb :=
def afterSetDirty (t : Tlb) (old : Walk) (page : Page) (level : PageLevel) (marked : Page) : Tlb :=
def change (t : Tlb) (r : Paging) : TlbOp → Tlb
def entries (t : Tlb) (r : Paging) (la : Bits 64) : List (PAddr × PageLevel) :=
def executable (t : Tlb) (isRam : PAddr → Bool) (r : Paging) (a : PAddr) : Bool :=
def lookup (t : Tlb) (r : Paging) (la : Bits 64) : List Walk :=
def markable (cpu : CpuModel) (r : Paging) (acc : Access) (e : PageEntry) : Bool :=
def markEvent (loc : Loc) (e : PageEntry) (f : PageEntry → PageEntry) : MemEvent :=
def marking (now : Walk) (r : Paging) (acc : Access) : Choice :=
def noteFault (t : Tlb) (r : Paging) (la : Bits 64) (acc : Access) : Tlb :=
def read (faults : Bool) (loc : Loc) (e : PageEntry) : MemEvent := .walkRead faults (loc.place e)
def sparesReadOnly (cpu : CpuModel) : Bool :=
def staysClean (cpu : CpuModel) (page : Page) : Bool := sparesReadOnly cpu && !page.writable
def targets (t : Tlb) (r : Paging) (la : Bits 64) : List (Walk × PAddr) :=
def unpagedAddress (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) : Translation :=
end Tlb
end X86
inductive Fill : MemEvent → Tlb → Prop
inductive SetDirty : MemEvent → Tlb → Prop
inductive Translate : Option MemEvent → Translation → Tlb → Prop
invalidates them. Finished lookups (the TLB), cached upper levels and lookups in progress are one
list of walks. The processor also writes the tables: it sets an entry's accessed flag before
mark that entry accessed. -/
marked entry permits it. SDM 3A 5.8, first note. -/
may keep every part of a page but the one that faulted. -/
module
namespace Tlb
namespace X86
public import X86.Machine.Memory
public import X86.Machine.Walk
read-only page. -/
SDM 3A 5.8. -/
using it and its dirty flag before a write. SDM 3A 5.8 and 5.10, APM 2 5.4.2 and 5.5. -/
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64)
variable (p : Profile) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (t : Tlb) in
variable (p : Profile) (cpu : CpuModel) (r : Paging) (t : Tlb) in
