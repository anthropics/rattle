-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestTlb

/-! The paging rules for guests. -/

@[expose] public section
namespace X86
namespace GuestTlb

def allowedBut (x : GuestAccess) (cause : NestedFaultCause) : Translation :=
  .pageFault (.nested
    { target := x, cause := cause, shadow := false, suppressVe := none
      readable := true, writable := true, executable := true, user := true })

/-- The answer without a second table. A large page may miss the APIC-access page, and no table may
lie on it. SDM 3C 32.4.5 and 32.4.6.2. -/
def unnestedAddress (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) : Translation :=
  if r.onApicAccessPage x.address && x.purpose != .largePage then
    allowedBut x (if x.purpose.isPage then .apicPage else .misplaced)
  else if !r.cr0.cd && x.type == writeBackType && isRam x.address then .ok x.address
  else .unmodelled

def largeOnApic (r : Paging) (g : GuestTlb) (x : GuestAccess) : Bool :=
  (x.purpose == .largePage && r.onApicAccessPage x.address) ||
    (g.lookup r x.address).any fun w =>
      w.level != .pt && (w.serves x).isSome && w.endsOn r.apicPage x.address

/-- A page found earlier lacks a flag, and the path now leads through a table whose address is too
wide for EPT: not even the root covers it. -/
def marksBeyond (r : Paging) (g : GuestTlb) (site : GuestUse) (x : GuestAccess) : Bool :=
  r.usesEpt && x.purpose.isTable && (g.lookup r x.address).isEmpty &&
    site.linear.any fun page =>
      ((g.walks r).lookup r (Bits.ofNat 64 (page * pageBytes))).any (·.lacksFlag)

variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb)
    (site : GuestUse) (x : GuestAccess) in
/-- Answers of the second table. -/
inductive Resolve : Option MemEvent → Translation → Prop
  | unnested (off : NestedWalk.root r = none) : Resolve none (unnestedAddress isRam r x)
  | beyond (root : NestedWalk)
      (on : NestedWalk.root r = some root) (wide : root.covers x.address = false) :
      Resolve none (NestedWalk.beyond x)
  | misplacedTable (w : NestedWalk) (table : PhysFrame)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (outside : table.holdsNested isRam r = false) :
      Resolve none (w.fault x .misplaced)
  | hit (w : NestedWalk) (page : Page)
      (held : w ∈ g.lookup r x.address) (serves : w.serves x = some page)
      (kept : !w.settled.contains site || p.allows .nestedFaultKeepsPage) :
      Resolve none (w.address page isRam r x)
  | fault (w : NestedWalk) (table : PhysFrame) (e : PageEntry) (cause : NestedFaultCause)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (refused : g.faultCause r (w.next cpu r x.address e) x site = some cause) :
      Resolve (some (Tlb.read (!site.code) (w.entry table x.address) e))
        ((w.next cpu r x.address e).fault x cause)
  | stale (w : NestedWalk) (cause : NestedFaultCause)
      (allowed : (w.failed && site.code) || (!w.failed && p.allows .spuriousPageFault))
      (held : w ∈ g.lookup r x.address) (refused : w.faultCause x site = some cause) :
      Resolve none (w.fault x cause)
  | logFull (w : NestedWalk)
      (held : w ∈ g.lookup r x.address) (full : g.logFull r && w.lacksFlag x) :
      Resolve none (w.fault x .logFull)
  /-- A large page may also reach the APIC-access page. SDM 3C 32.4.5. -/
  | largeApic (reaches : g.largeOnApic r x) : Resolve none (allowedBut x .apicPage)
  /-- The walk that sets flags may cut a table's address that is too wide for EPT, which is not
  modelled. -/
  | wideTable (marks : g.marksBeyond r site x) : Resolve none .unmodelled

variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb) in
/-- Answers to a lookup: a fault in the guest's own tables, or an answer of the second table.
SDM 3C 31.3.3.3, APM 2 15.25.6. -/
inductive Translate : Lookup → Option MemEvent → Translation → GuestTlb → Prop
  | pageFault {la : Bits 64} {acc : Access} {e e' : Option MemEvent} {cause : PageFaultCause}
