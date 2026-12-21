





        x.push ⟨a.1, la, false, false, code, .from a.2 values⟩ missed)
      ((Bytes.from a.2 values).read code, m,
      Option (MemEvent × Mmu × ReadAhead)
      see x.1 (e.trim x.2) old)
    (acc : Access) (m : Mmu) (old : Option ReadAhead) : ReadAheadOracle →
    (waiting : Bits 64)
    guardThen (!r.inGuest) (y.1, { m with tlb := y.2 }, x.note y.1)
    guardThen (r.inGuest && a.isNested) (y.1, { m with guestTlb := y.2 }, x.note y.1)
    guardThen inPage
    guardThen r.inGuest (y.1, { m with guestTlb := y.2 }, x.note y.1)
    let a ← (m.sources isRam r la)[k]?
    let inPage := !values.isEmpty && la.toNat % pageBytes + values.length ≤ᵇ pageBytes
    let x ← (m.entries cpu r waiting acc)[k]?
    let x ← old
    let x ← old
    let x ← old
    let x ← old
    let y ← GuestTlb.fill p cpu r m.guestTlb e a
    let y ← GuestTlb.setDirty p cpu r m.guestTlb e (.linear waiting acc) a
    let y ← Tlb.fill p cpu r m.tlb e a
    pure (Tlb.read (faults := false) (List.range' x.1 x.2.entryBytes) e, m,
  | .dirty e a => do
  | .fill e a => do
  | .guestFill e a => do
  | .read k la values missed code => do
  | .watch k e => do
  | dirty (e : PageEntry) (a : GuestDirtyOracle)
  | fill (e : PageEntry) (a : FillOracle)
  | guestFill (e : PageEntry) (a : GuestFillOracle)
  | read (target : Nat) (la : Bits 64) (values : List Byte) (missed : Nat) (code : Bool)
  | watch (entry : Nat) (e : PageEntry)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! An executable version of the rules for reads that pass a page walk. -/
@[expose] public section
def ReadAhead.step (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging)
end X86
inductive ReadAheadOracle
module
namespace X86
public import X86.Exec.GuestPaging
