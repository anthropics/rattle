-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestPaging

/-! The translations that a processor caches. The rules are those of `Tlb` outside guests, and of
`GuestTlb` inside them and for physical addresses. -/

@[expose] public section
namespace X86

/-- The host's walks change under a guest only by a flush that names them. -/
def Tlb.changeHost (t : Tlb) (r : Paging) (v : TlbOp) : Tlb :=
  match v, r.space with
  | .flush f, some s => if f.asids.has 0#32 then t.change (s.host.view r) v else t
  | .flush f, none => if f.asids.has 0#32 then t.change r v else t
  | _, some _ => t
  | _, none => t.change r v

def TlbFlush.dropsHost (f : TlbFlush) (r : Paging) (w : Walk) : Bool :=
  (Tlb.changeHost [w] r (.flush f)).isEmpty

structure Mmu where
  tlb : Tlb
  guestTlb : GuestTlb

namespace Mmu
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (m : Mmu)

def empty : Mmu := ⟨[], .empty⟩

def change (v : TlbOp) : Mmu := ⟨m.tlb.changeHost r v, m.guestTlb.change r v⟩

/-- Nothing that `f` names is held. -/
def spared (f : TlbFlush) : Bool :=
  !m.tlb.any (f.dropsHost r)
    && m.guestTlb.linear.all (fun x => !x.1.drops x.2 r (.flush f))
    && m.guestTlb.nested.all fun w => !w.droppedBy (.flush f)

/-- Carry out `f`, but keep the pages of linear addresses, marked stale. -/
def expire (f : TlbFlush) : Mmu :=
  let rest := m.change r (.flush f)
  let host := m.tlb.filter (f.dropsHost r)
  let guest := m.guestTlb.linear.filter fun x => x.1.drops x.2 r (.flush f)
  { rest with
    tlb := rest.tlb ++ host.filterMap Walk.lingering
    guestTlb.linear := rest.guestTlb.linear ++ guest.filterMap fun x => x.2.lingering.map (x.1, ·) }

/-- Drop the stale pages that `f` names. -/
def sweep (f : TlbFlush) : Mmu :=
  { m with
    tlb := m.tlb.filter fun w => !(w.stale && f.dropsHost r w)
