





















      (answer : GuestTlb.Translate p cpu isRam r m.guestTlb q e a g)
      (answer : Tlb.Translate p cpu isRam r la acc m.tlb e a t) (outside : r.inGuest = false) :
      (inside : r.inGuest || q.linear?.isNone) : Translate q e a { m with guestTlb := g }
      (marked : GuestTlb.SetDirty p cpu r m.guestTlb q nested e g) (inside : r.inGuest) :
      (marked : Tlb.SetDirty p cpu r la acc m.tlb e t) (outside : r.inGuest = false) :
      Evict { m with guestTlb.linear := m.guestTlb.linear.eraseIdx k }
      Evict { m with guestTlb.nested := m.guestTlb.nested.eraseIdx k }
      Evict { m with tlb := before ++ after }
      Fill e { m with guestTlb := g }
      Fill e { m with tlb := t }
      m.guestTlb.linear.filter fun x => !(x.2.stale && x.1.drops x.2 r (.flush f)) }
      SetDirty (.linear la acc) false e { m with tlb := t }
      SetDirty q nested e { m with guestTlb := g }
      Translate (.linear la acc) e a { m with tlb := t }
    && m.guestTlb.linear.all (fun x => !x.1.drops x.2 r (.flush f))
    && m.guestTlb.nested.all fun w => !w.droppedBy (.flush f)
    guestTlb.linear :=
    guestTlb.linear := rest.guestTlb.linear ++ guest.filterMap fun x => x.2.lingering.map (x.1, ·) }
    tlb := m.tlb.filter fun w => !(w.stale && f.dropsHost r w)
    tlb := rest.tlb ++ host.filterMap Walk.lingering
  !m.tlb.any (f.dropsHost r)
  (if r.inGuest then m.guestTlb.targets r la else plain).filter fun x => isRam x.2
  (p.allows .patchUndefined && isRam a) || m.executable isRam r a
  (Tlb.changeHost [w] r (.flush f)).isEmpty
  guestTlb : GuestTlb
  if r.inGuest then m.guestTlb.entries cpu r la acc else m.tlb.entries r la
  if r.inGuest then m.guestTlb.executable isRam r a else m.tlb.executable isRam r a
  let guest := m.guestTlb.linear.filter fun x => x.1.drops x.2 r (.flush f)
  let host := m.tlb.filter (f.dropsHost r)
  let plain := (m.tlb.targets r la).map fun x => (WalkPair.mk (some x.1) none, x.2)
  let rest := m.change r (.flush f)
  match v, r.space with
  tlb : Tlb
  { m with
  { rest with
  | .flush f, none => if f.asids.has 0#32 then t.change r v else t
  | .flush f, some s => if f.asids.has 0#32 then t.change (s.host.view r) v else t
  | _, none => t.change r v
  | _, some _ => t
  | guest {g : GuestTlb} (fill : GuestTlb.Fill p cpu r m.guestTlb e g) (inside : r.inGuest) :
  | guest {q : Lookup} {e : Option MemEvent} {a : Translation} {g : GuestTlb}
  | guest {q : Lookup} {nested : Bool} {e : MemEvent} {g : GuestTlb}
  | host (before after : Tlb) (w : Walk) (held : m.tlb = before ++ w :: after) :
  | host {la : Bits 64} {acc : Access} {e : MemEvent} {t : Tlb}
  | host {la : Bits 64} {acc : Access} {e : Option MemEvent} {a : Translation} {t : Tlb}
  | host {t : Tlb} (fill : Tlb.Fill p cpu r m.tlb e t) (outside : r.inGuest = false) :
  | linear (k : Nat) (held : k < m.guestTlb.linear.length) :
  | nested (k : Nat) (held : k < m.guestTlb.nested.length) :
  ⟨m.tlb.filter (·.stale), { GuestTlb.empty with linear := m.guestTlb.linear.filter (·.2.stale) }⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The translations that a processor caches. The rules are those of `Tlb` outside guests, and of
/-- Carry out `f`, but keep the pages of linear addresses, marked stale. -/
/-- Dirty flags set while a write waits for its translation, in the second table if `nested`. -/
/-- Drop the stale pages that `f` names. -/
/-- Nothing that `f` names is held. -/
/-- The host's walks change under a guest only by a flush that names them. -/
/-- Under `patchUndefined` only serializing makes another's code safe to run. SDM 3A 11.1.3. -/
@[expose] public section
`GuestTlb` inside them and for physical addresses. -/
def change (v : TlbOp) : Mmu := ⟨m.tlb.changeHost r v, m.guestTlb.change r v⟩
def empty : Mmu := ⟨[], .empty⟩
def entries (la : Bits 64) (acc : Access) : List (PAddr × PageLevel) :=
def executable (a : PAddr) : Bool :=
def expire (f : TlbFlush) : Mmu :=
def mayHoldCode (a : PAddr) : Bool :=
def spared (f : TlbFlush) : Bool :=
def stale : Mmu :=
def sweep (f : TlbFlush) : Mmu :=
def targets (la : Bits 64) : List (WalkPair × PAddr) :=
def Tlb.changeHost (t : Tlb) (r : Paging) (v : TlbOp) : Tlb :=
def TlbFlush.dropsHost (f : TlbFlush) (r : Paging) (w : Walk) : Bool :=
end Mmu
end X86
inductive Evict : Mmu → Prop
inductive Fill (e : MemEvent) : Mmu → Prop
inductive SetDirty : Lookup → (nested : Bool) → MemEvent → Mmu → Prop
inductive Translate : Lookup → Option MemEvent → Translation → Mmu → Prop
module
namespace Mmu
namespace X86
public import X86.Machine.Guest.GuestPaging
structure Mmu where
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (m : Mmu)
