-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory
public import X86.Machine.Walk

/-! A processor remembers page lookups and may use them after the tables change, until software
invalidates them. Finished lookups (the TLB), cached upper levels and lookups in progress are one
list of walks. The processor also writes the tables: it sets an entry's accessed flag before
using it and its dirty flag before a write. SDM 3A 5.8 and 5.10, APM 2 5.4.2 and 5.5. -/

@[expose] public section
namespace X86

abbrev Tlb := List Walk

namespace Tlb

/-! ## Held walks -/

/-- A failed lookup is noted in the walks that it concerns. Only `afterFault` drops them for it. -/
def noteFault (t : Tlb) (r : Paging) (la : Bits 64) (acc : Access) : Tlb :=
  let x := Walk.part r la acc
  t.map fun w =>
    if w.faultedBy r la acc then { w with failures := x :: w.failures.erase x } else w

/-- A page fault that is raised drops the walks that noted it (SDM 3A 5.10.4.1, APM 2 5.5.3). Chips
may keep every part of a page but the one that faulted. -/
def afterFault (t : Tlb) (r : Paging) (la : Bits 64) (acc : Access) : Tlb :=
  let x := Walk.part r la acc
  t.filterMap fun w =>
    if w.faultedBy r la acc && w.failures.contains x then w.without x else some w

def change (t : Tlb) (r : Paging) : TlbOp → Tlb
  | .newControls => t ++ t.filterMap (·.reread r)
  | .addPdptes top => t ++ top.zipIdx.map fun x => .ofPdpte r x.1 x.2
  | .faulted la acc => t.afterFault r la acc
  | v => t.filter fun w => !w.droppedBy r v

/-- The walks usable for `la`. -/
def lookup (t : Tlb) (r : Paging) (la : Bits 64) : List Walk :=
  if r.cr0.pg then (Walk.root r :: t).filter (·.covers r la) else []

/-- A cached walk lets code run at this address, or paging is off. -/
def executable (t : Tlb) (isRam : PAddr → Bool) (r : Paging) (a : PAddr) : Bool :=
  isRam a && (!r.cr0.pg || t.any (·.executes r a))

/-- The entries that a walk for `la` may read next, with their levels. -/
def entries (t : Tlb) (r : Paging) (la : Bits 64) : List (PAddr × PageLevel) :=
  (t.lookup r la).filterMap fun w =>
    match w.result with
    | .table table => some (w.entryAddress table la, w.level)
    | _ => none

/-- Finished walks for `la`, and the cacheable addresses to which they lead. -/
def targets (t : Tlb) (r : Paging) (la : Bits 64) : List (Walk × PAddr) :=
  (t.lookup r la).filterMap fun w =>
    match w.result with
    | .page page =>
      if w.permissions.accessed && page.writeBack then some (w, w.target page la) else none
    | _ => none

/-! ## Walking and translating -/

def read (faults : Bool) (loc : Loc) (e : PageEntry) : MemEvent := .walkRead faults (loc.place e)

def markEvent (loc : Loc) (e : PageEntry) (f : PageEntry → PageEntry) : MemEvent :=
  .walkUpdate (loc.change e (f e))

variable (p : Profile) (cpu : CpuModel) (r : Paging) (t : Tlb) in
/-- At any time and for any address, the walker may read the entry below a table it holds, or
mark that entry accessed. -/
inductive Fill : MemEvent → Tlb → Prop
  | extend (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (valid : (w.next cpu r la e).failed = false) :
      Fill (read (faults := false) (w.entry table la) e) (w.next cpu r la e :: t)
  | setAccessed (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (valid : (w.next cpu r la e).failed = false)
      (above : w.permissions.accessed)
      (clear : (w.next cpu r la e).permissions.accessed = false) :
      Fill (markEvent (w.entry table la) e PageEntry.setAccessed)
        (w.next cpu r la e.setAccessed :: t)
  /-- As `extend`, but the entry fails the walk and the failed walk is kept. It needs
  `earlyWalkFault` unless `w.level` is `.paePdpt`. -/
  | failEarly (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
      (allowed : p.allows .earlyWalkFault || w.level == .paePdpt)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
