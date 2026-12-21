-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.GuestPaging

/-! An executable version of the rules for reads that pass a page walk. -/

@[expose] public section
namespace X86

inductive ReadAheadOracle
  | watch (entry : Nat) (e : PageEntry)
  | fill (e : PageEntry) (a : FillOracle)
  | guestFill (e : PageEntry) (a : GuestFillOracle)
  | dirty (e : PageEntry) (a : GuestDirtyOracle)
  | read (target : Nat) (la : Bits 64) (values : List Byte) (missed : Nat) (code : Bool)

def ReadAhead.step (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging)
    (waiting : Bits 64)
    (acc : Access) (m : Mmu) (old : Option ReadAhead) : ReadAheadOracle →
      Option (MemEvent × Mmu × ReadAhead)
  | .watch k e => do
    let x ← (m.entries cpu r waiting acc)[k]?
