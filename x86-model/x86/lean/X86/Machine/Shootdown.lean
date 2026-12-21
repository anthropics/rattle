










      ShootdownOrdered s x i
      ShootdownPrefetch m i t
    && (if x.expired then c.mmu.stale else c.mmu).spared c.regs.paging x.request
    (rest : List (PendingShootdown n)) : Machine n Mem :=
    (rest : List (PendingShootdown n)) : Machine n Mem :=
    else c.mmu.change c.regs.paging (.flush x.request)
    if x.expired then c.mmu.sweep c.regs.paging x.request
    platform.shootdowns := rest }
    platform.shootdowns := { x with expired := true } :: rest }
    processors := s.processors.set x.target { c with mmu := c.mmu.expire c.regs.paging x.request }
    processors := s.processors.set x.target { c with mmu := mmu, readAhead := none }
  (x.request.pcid.any (· != c.regs.paging.pcid) || !x.request.asids.has c.regs.paging.asid)
  /-- Memory could serve a drain. The state after it is not kept. -/
  else .invlpgbSkipsOtherAsid
  if f.asids.has c.regs.paging.asid && !c.regs.paging.inGuest then .invlpgbSkipsBystander
  let c := s.processors.get x.target
  let c := s.processors.get x.target
  let mmu :=
  { s with
  { s with
  | drained {m : Mem} (served : M s.mem (.processor i, some (.fence .drain)) m) :
  | dropped {t : Mem} (served : M m (.processor i, some (.fence .discardPrefetch)) t) :
  | kept (allowed : cfg.profile.allows .invlpgbKeepsCode) : ShootdownPrefetch m i m
  | skipped (allowed : cfg.profile.allows (x.passing i)) : ShootdownOrdered s x i
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How a processor carries out a broadcast invalidation, and what it waits for. -/
/-- A shootdown has waited long enough for the stores of processor `i`. -/
/-- The choice that lets `f` skip a bystander. -/
/-- The processor runs in another context than `x` names, and has nothing left to drop. -/
/-- The target of `x` drops its early reads and the translations that `x` names, only stale ones if
/-- The translations of `x` expire at its target, and the rest of `x` stays pending. -/
/-- What a shootdown does to the code that processor `i` fetched early. -/
@[expose] public section
`x` has expired. `rest` is still pending. -/
def Machine.shootdown (s : Machine n Mem) (x : PendingShootdown n)
def Machine.splitShootdown (s : Machine n Mem) (x : PendingShootdown n)
def Processor.bystander (c : Processor) (x : PendingShootdown n) : Bool :=
def Processor.skippedUnder (c : Processor) (f : TlbFlush) : Choice :=
end X86
inductive Machine.ShootdownOrdered (s : Machine n Mem) (x : PendingShootdown n) (i : Fin n) : Prop
inductive Machine.ShootdownPrefetch (m : Mem) (i : Fin n) : Mem → Prop
module
namespace X86
public import X86.Machine.Machine
variable (cfg : Config n) (M : MemorySystem (Fin n) Mem)
variable {n : Nat} {Mem : Type}
