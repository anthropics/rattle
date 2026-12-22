















        && !(w.next cpu r la e).permissions.accessed)
        && (page.dirty || !acc.needsDirty || staysClean cpu page))
        && priorityClass vector == priorityClass top && (a.irr &&& a.offered).bit vector.toNat)
        (.deliver (.external a.spuriousVector), { a with priorityRaced := false })
        (w.next cpu r la e.setDirty).address page isRam la, w.next cpu r la e.setDirty :: t)
        else p.allows .spuriousPageFault && w.keeps (Walk.part r la acc))
      && acc.needsDirty && (old.faultCause r acc).isNone
      && old.keeps (Walk.part r la acc) && !(page.dirty && old.permissions.accessed)
      && w.permissions.accessed && markable cpu r acc e)
      (.deliver (.external vector), a.dispatch vector)
      (.ignoredInit, { a with initPending := false })
      (.pageFault cause, t.noteFault r la acc)
      (markEvent (w.entry table la) e PageEntry.setAccessed, w.next cpu r la e.setAccessed :: t)
      (read (faults := false) (w.entry table la) e, w.next cpu r la e :: t)
      (some (markEvent (w.entry table la) e PageEntry.setDirty),
      (w.address page isRam la, t)
      guardThen (r.takesInterrupts a && a.raced)
      guardThen (r.takesInterrupts a) (.deliver (.external vector), a.dispatch vector)
      let vector ← a.deliverable
    (acc : Access) (t : Tlb) (e : PageEntry) :
    (acc : Access) (t : Tlb) (w : Walk) : Option (Translation × Tlb) :=
    (e : PageEntry) (j k : Nat) : Option (MemEvent × Tlb) := do
    (markEvent (w.entry table la) e PageEntry.setDirty, t.afterSetDirty old page w.level now)
    else do
    FillOracle → Option (MemEvent × Tlb)
    guardThen (!(table.writeBack && isRam table.base)) (none, .unmodelled, t)
    guardThen (!(w.next cpu r la e).failed && w.permissions.accessed
    guardThen (!(w.next cpu r la e).failed || (p.allows .earlyWalkFault || w.level == .paePdpt))
    guardThen (acc.needsDirty && !e.dirty && (w.next cpu r la e.setDirty).permits r acc)
    guardThen (if w.failed then acc.isFetch || w.pinned r
    guardThen (p.allows .earlierVectorFirst && r.takesInterrupts a && !r.masks top
    guardThen (r.takes a .init && r.virt.isBare && r.nmiBlocked && a.initPending)
    guardThen (r.takesInterrupts a) (.deliver (.external vector), { a with extIntPending := none })
    guardThen (w.keeps (Walk.part r la acc) && w.permits r acc
    if a.deliverable.all r.masks then
    let cause ← (w.next cpu r la e).faultCause r acc
    let page ← (w.next cpu r la e.setDirty).result.page?
    let table ← w.result.table?
    let table ← w.result.table?
    let table ← w.result.table?
    let table ← w.result.table?
    let table ← w.result.table?
    let top ← a.deliverable
    let vector ← a.extIntPending
    let w ← (t.lookup r la)[k]?
    let w ← (t.lookup r la)[k]?
    let w ← (t.lookup r la)[k]?
    let w ← (t.lookup r la)[k]?
    let w ← (t.lookup r la)[k]?
    let w ← (t.lookup r other)[k]?
    let y ← consult p cpu isRam r la acc t w
    pure (none, y.1, y.2)
    pure (some (read (!acc.isFetch) (w.entry table la) e), .pageFault cause, t.noteFault r la acc)
    TranslateOracle → Option (Option MemEvent × Translation × Tlb)
  /-- In a guest: a page fault and where its read lands, or an answer of the second table. -/
  guardThen (p.allows (marking (w.next cpu r la e.setDirty) r acc)
  let now ← (w.next cpu r la e).result.page?
  let old ← (t.lookup r la)[j]?
  let page ← old.result.page?
  let table ← w.result.table?
  let w ← (t.lookup r la)[k]?
  match w.faultCause r acc, w.result with
  | .cached k => do
  | .diverted x => guardThen (r.diverts a x) (.diverted x, a)
  | .earlier vector => do
  | .extend k la => do
  | .extInt => do
  | .fault k => do
  | .ignoredInit =>
  | .init => guardThen (r.takes a .init && a.initPending) (.init, a.afterInit)
  | .nmi => guardThen (r.takesNmi a && a.nmiPending) (.deliver (.nmi a.nmiSources), a.afterNmi)
  | .noWalk => guardThen (!r.cr0.pg) (none, unpagedAddress isRam r la, t)
  | .outsideRam k other => do
  | .page leaf => some leaf
  | .placed _ _ | .nested _ _ | .markRefused _ _ | .logFull _ | .largeApic | .wideTable => none
  | .setAccessed k la => do
  | .setDirty k => do
  | .sipi => do guardThen (r.takes a .sipi && !a.initPending) (.sipi (← a.sipiVector), a)
  | .table frame => some frame
  | .user => guardThen (r.takesUser a && r.uintr.pending) (.user, a)
  | .vector =>
  | _ => none
  | _ => none
  | cached (walk : Nat)
  | diverted (x : Arrival)
  | earlier (vector : Bits 8)
  | extend (table : Nat) (la : Bits 64)
  | fault (table : Nat)
  | init | ignoredInit | sipi | nmi | extInt | vector | user
  | largeApic
  | logFull (walk : Nat)
  | markRefused (table through : Nat)
  | nested (need : Nat) (second : TranslateOracle)
  | none, .failed _ => none
  | none, .page page =>
  | none, .table table => guardThen (!(table.writeBack && isRam table.base)) (.unmodelled, t)
  | noWalk
  | outsideRam (table : Nat) (other : Bits 64)
  | placed (first : TranslateOracle) (place : Nat)
  | setAccessed (table : Nat) (la : Bits 64)
  | setDirty (table : Nat)
  | some cause, _ =>
  | wideTable
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Executable versions of the paging and interrupt rules. An oracle names the rule and the
@[expose] public section
@[inline] def guardThen (b : Bool) (a : α) : Option α := if b then some a else none
def accept (p : Profile) (r : Regs) (a : Apic) : AcceptOracle → Option (Accepted × Apic)
def Tlb.consult (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64)
def Tlb.fill (p : Profile) (cpu : CpuModel) (r : Paging) (t : Tlb) (e : PageEntry) :
def Tlb.setDirty (p : Profile) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (t : Tlb)
def Tlb.translate (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64)
def WalkResult.page? : WalkResult → Option Page
def WalkResult.table? : WalkResult → Option PhysFrame
end X86
inductive AcceptOracle
inductive FillOracle
inductive TranslateOracle
module
namespace X86
positions, among the walks usable for the address, of those it uses; `e` is the entry read. -/
public import X86.Machine.Accept
public import X86.Machine.ReadAhead
variable {α : Type}
