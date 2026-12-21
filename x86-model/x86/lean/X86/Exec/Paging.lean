-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.ReadAhead
public import X86.Machine.Accept

/-! Executable versions of the paging and interrupt rules. An oracle names the rule and the
positions, among the walks usable for the address, of those it uses; `e` is the entry read. -/

@[expose] public section
namespace X86

inductive FillOracle
  | extend (table : Nat) (la : Bits 64)
  | setAccessed (table : Nat) (la : Bits 64)

inductive TranslateOracle
  | noWalk
  | cached (walk : Nat)
  | setDirty (table : Nat)
  | fault (table : Nat)
  | outsideRam (table : Nat) (other : Bits 64)
  /-- In a guest: a page fault and where its read lands, or an answer of the second table. -/
  | placed (first : TranslateOracle) (place : Nat)
  | nested (need : Nat) (second : TranslateOracle)
  | markRefused (table through : Nat)
  | logFull (walk : Nat)
  | largeApic
  | wideTable

variable {α : Type}

@[inline] def guardThen (b : Bool) (a : α) : Option α := if b then some a else none

def WalkResult.table? : WalkResult → Option PhysFrame
  | .table frame => some frame
  | _ => none

def WalkResult.page? : WalkResult → Option Page
  | .page leaf => some leaf
  | _ => none

def Tlb.fill (p : Profile) (cpu : CpuModel) (r : Paging) (t : Tlb) (e : PageEntry) :
    FillOracle → Option (MemEvent × Tlb)
  | .extend k la => do
    let w ← (t.lookup r la)[k]?
    let table ← w.result.table?
    guardThen (!(w.next cpu r la e).failed || (p.allows .earlyWalkFault || w.level == .paePdpt))
      (read (faults := false) (w.entry table la) e, w.next cpu r la e :: t)
  | .setAccessed k la => do
    let w ← (t.lookup r la)[k]?
    let table ← w.result.table?
    guardThen (!(w.next cpu r la e).failed && w.permissions.accessed
        && !(w.next cpu r la e).permissions.accessed)
      (markEvent (w.entry table la) e PageEntry.setAccessed, w.next cpu r la e.setAccessed :: t)

def Tlb.consult (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64)
    (acc : Access) (t : Tlb) (w : Walk) : Option (Translation × Tlb) :=
  match w.faultCause r acc, w.result with
  | some cause, _ =>
    guardThen (if w.failed then acc.isFetch || w.pinned r
        else p.allows .spuriousPageFault && w.keeps (Walk.part r la acc))
      (.pageFault cause, t.noteFault r la acc)
  | none, .page page =>
    guardThen (w.keeps (Walk.part r la acc) && w.permits r acc
        && (page.dirty || !acc.needsDirty || staysClean cpu page))
      (w.address page isRam la, t)
  | none, .table table => guardThen (!(table.writeBack && isRam table.base)) (.unmodelled, t)
  | none, .failed _ => none

