-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.Paging
public import X86.Machine.Guest.GuestPaging

/-! Executable versions of the paging rules for guests. -/

@[expose] public section
namespace X86

inductive DirtyOracle
  | mark (table : Nat)
  | apart (old table : Nat)

inductive GuestFillOracle
  | guest (first : FillOracle) (place : Nat)
  | extend (table : Nat) (a : PAddr)
  | setAccessed (table : Nat) (a : PAddr)
  | tableDirty (q : Lookup) (need : Nat) (dirty : DirtyOracle)

inductive GuestDirtyOracle
  | guest (first : TranslateOracle) (place : Nat)
  | apart (old table place : Nat)
  | nested (need : Nat) (dirty : DirtyOracle)

def GuestDirtyOracle.isNested : GuestDirtyOracle → Bool
  | .nested _ _ => true
  | _ => false

namespace GuestTlb
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb)
  (e : PageEntry)

def unwalked (x : GuestAccess) : Option NestedWalk → Option Translation
  | none => some (unnestedAddress isRam r x)
  | some root => guardThen (!root.covers x.address) (NestedWalk.beyond x)

def consult (site : GuestUse) (x : GuestAccess) (w : NestedWalk) : Option Translation :=
  match w.faultCause x site, w.result with
  | some cause, _ =>
    guardThen ((w.failed && site.code) || (!w.failed && p.allows .spuriousPageFault))
      (w.fault x cause)
  | none, .table table =>
    guardThen (!table.holdsNested isRam r) (w.fault x .misplaced)
  | none, _ => (w.serves x).bind fun page =>
    guardThen (!w.settled.contains site || p.allows .nestedFaultKeepsPage)
      (w.address page isRam r x)

def resolve (site : GuestUse) (x : GuestAccess) :
    TranslateOracle → Option (Option MemEvent × Translation)
  | .noWalk => do pure (none, ← unwalked isRam r x (NestedWalk.root r))
  | .cached k => do
    let w ← (g.lookup r x.address)[k]?
    pure (none, ← consult p isRam r site x w)
  | .fault k => do
    let w ← (g.lookup r x.address)[k]?
    let table ← w.result.table?
    let cause ← g.faultCause r (w.next cpu r x.address e) x site
    pure (some (Tlb.read (!site.code) (w.entry table x.address) e),
      (w.next cpu r x.address e).fault x cause)
  | .logFull k => do
    let w ← (g.lookup r x.address)[k]?
    guardThen (g.logFull r && w.lacksFlag x) (none, w.fault x .logFull)
  | .largeApic => guardThen (g.largeOnApic r x) (none, allowedBut x .apicPage)
  | .wideTable => guardThen (g.marksBeyond r site x) (none, .unmodelled)
  | .setDirty _ | .outsideRam _ _ | .placed _ _ | .nested _ _ | .markRefused _ _ => none

def translate (q : Lookup) : TranslateOracle → Option (Option MemEvent × Translation × GuestTlb)
  | .placed first k => do
    let x ← q.linear?
    let y ← Tlb.translate p cpu isRam r x.1 x.2 (g.walks r) e first
    let m ← (g.placesOf r (g.nestedAccesses cpu r q) y.1)[k]?
