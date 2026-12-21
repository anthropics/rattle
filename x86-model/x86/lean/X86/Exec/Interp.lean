-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Step
public import X86.Exec.EarlyReads

/-! An executable form of the step relation. An `Action` resolves all the nondeterminism of one
step, including a guess at what memory will answer; `next` checks it and computes the step. -/

@[expose] public section
namespace X86

/-- An answer for each kind of request. -/
structure Oracle where
  number : Nat
  flag : Bool
  code : Option (List Byte)
  register : Option (Bits 64)
  entry : PageEntry
  lookup : TranslateOracle

inductive ProcessorAction
  | execute (reply : Oracle)
  | interrupt (a : AcceptOracle)
  | receive (s : ApicSignal)
  | lose (page : Bits 8)
  | walk (entry : PageEntry) (a : FillOracle)
  | setDirty (entry : PageEntry) (old table : Nat)
  | readAhead (a : ReadAheadOracle)
  | answerEarly
  | evict (k : Nat)
  | guestWalk (entry : PageEntry) (a : GuestFillOracle)
  | guestSetDirty (entry : PageEntry) (a : GuestDirtyOracle)
  | evictLinear (k : Nat)
  | evictNested (k : Nat)
  | prefetch (a : PAddr)
  | lease (e : MemEvent)

inductive Action (n : Nat)
  /-- `k` is the position of a received message, or says how a fetch is served. -/
  | processor (i : Fin n) (a : ProcessorAction) (k : Nat)
  | propagate (a : Agent (Fin n)) (k : Nat)
  | repeatStore (a : Agent (Fin n)) (k : Nat)
  | device (d : Nat) (e : DeviceAccess)
  | deviceInterrupt (m : ApicMessage)
  | tick (i : Fin n)
  | timer (i : Fin n) (which : TimerKind)
  | shootdown (k : Nat) (keepCode : Bool)
  | skipShootdown (k : Nat)
  | splitShootdown (k : Nat)

namespace Interp
section
variable {π : Type} [DecidableEq π]

/-- 0: from memory, dropping the copies that cannot fail a fetch. 1: from memory or failing, with
all copies kept. Otherwise from copy `k - 2`. `Memory.Serve` has the sources. -/
def serveFetch (p : Profile) (m : Memory π) (i : Agent π) (loc : Loc) (b : Option (List Byte)) :
    (k : Nat) → Option (Memory π)
  | .zero => guardThen (b == m.fetched i loc) (m.afterFetch i [] (m.prefetched.get i))
  | .succ .zero =>
    let stale := loc.flatMap (m.stale i)
    let patched := b == m.fetched i loc || (b == none && stale.any (!·.rewritten))
    guardThen ((p.allows .patchUndefined && patched)
      || (b == none && p.allows .staleOwnCode && stale.any (·.rewritten))
      || (b == none && p.allows .streamedCodeMissed
        && (m.unsettled i loc || stale.any (·.streamed)))) m
  | .succ (.succ k) => do
    let held := m.prefetched.get i
    let x ← held[k]?
    let bytes := x.bytes.take loc.length
    guardThen (!x.rewritten && loc == Bytes.loc bytes && b == some (bytes.map (·.2)))
      (m.afterFetch i (held.take k) (held.drop (k + 1)))

def serveMemory (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : MemEvent → Option (Memory π)
  | .load bytes => guardThen (m.canLoad p i bytes.loc && (m.view i).holds bytes) m
  | .store kind bytes => some ((m.enqueue i (.write kind bytes)).noteWrites i kind bytes.loc)
  | .rmw who changes =>
    guardThen (m.canRmw p i (changes.map (·.addr)) who && m.contents.holds (oldBytes changes))
      ((m.land (i.isProcessor && who == .lock) (newBytes changes)).noteWrites i .plain
        (who.noticed changes))
  | .fence (.buffered k) => some (m.enqueue i (.fence k))
  | .fence .lfence => guardThen (!m.fenced i) m
  | .fence .drain => guardThen (m.drained i) m
  | .fence .discardPrefetch => some (m.setPrefetched i [])
  | .fence .discardRewritten => some (m.dropRewritten i)
  | .fetch loc b => serveFetch p m i loc b k
  | .prefetch a => some (m.addPrefetched i a)
  | .walkRead faults bytes =>
    guardThen
      ((m.view i).holds bytes || (p.allows (Memory.skipChoice faults) && m.contents.holds bytes)) m
  | .walkUpdate changes =>
    guardThen (m.canWalkUpdate p i (changes.map (·.addr)) && m.contents.holds (oldBytes changes))
      (m.land (noticed := false) (newBytes changes))

def propagate (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : Option (Memory π) := do
  let q := m.buffer.get i
  let e ← q[k]?
  guardThen ((q.take k).all (e.passes p))
    ((m.land i.isProcessor e.bytes).setBuffer i (q.take k ++ q.drop (k + 1)))

def repeatStore (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : Option (Memory π) := do
  let q := m.buffer.get i
  let e ← q[k]?
  guardThen ((q.take k).all (e.passes p) && p.allows .repeatedStores && e.isWrite .string)
    (m.land i.isProcessor e.bytes)

end
variable {n : Nat}

def platformAnswer (x : Oracle) : (q : PlatformReq) → q.Ans
  | .invlpgb _ | .writeMsr _ _ | .ipi _ | .eoi _ | .portOut _ _ => ()
  | .tlbsync => x.flag
  | .readMsr _ | .random => x.register
  | .portIn port => Bits.ofNat port.width.size.bits x.number
  | .clock => x.number

def lookUpForGuest (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor)
    (x : Oracle) (q : Lookup) : Option (Translation × ProcessorEvent × Processor) := do
  let y ← GuestTlb.translate p cpu isRam c.regs.paging c.guestTlb x.entry q x.lookup
  pure (y.2.1, .ofTranslation y.1, { c with guestTlb := y.2.2 })

def answer (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor) (x : Oracle) :
    (q : Req) → Option (q.Ans × ProcessorEvent × Processor)
  | .any bound => guardThen (x.number ≤ᵇ bound) (x.number, .tau, c)
  | .choice d => guardThen ((p d).admits x.flag) (x.flag, .tau, c)
  | .translate la acc =>
    if c.regs.virt.inGuest then lookUpForGuest p cpu isRam c x (.linear la acc) else do
      let y ← Tlb.translate p cpu isRam c.regs.paging la acc c.tlb x.entry x.lookup
      pure (y.2.1, .ofTranslation y.1, { c with tlb := y.2.2 })
  | .fetch loc => some (x.code, .memory (.fetch loc x.code), c)
  | .load loc =>
    let v := Bits.ofNat (8 * loc.length) x.number
    some (v, .memory (.load (loc.place v)), c)
  | .store kind bytes => some ((), .memory (.store kind bytes), c)
  | .rmw who loc f =>
    let old := Bits.ofNat (8 * loc.length) x.number
    some (old, .memory (.rmw who (loc.change old (f old))), c)
  | .fence f => some ((), .memory (.fence f), c)
  | .persist f => some ((), .tau, { c with regs := f c.regs })
  | .translatePhysical a kind => lookUpForGuest p cpu isRam c x (.physical a kind)
  | .virt q => some (c.answerVirt isRam q, .tau, c)
  | .changeTlb v => some ((), .tau, c.changeTlb v)
  | .readApic => some (c.apic, .tau, c)
  | .writeApic f => some ((), .tau, { c with apic := f c.apic })
  | .platform q => some (platformAnswer x q, .platform q (platformAnswer x q), c)

def execute (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor)
    (x : Oracle) : Status → Option (ProcessorEvent × Processor)
  | .ready => some (.tau, c.enter isa cpu .instruction)
  | .stopped (.waiting _) => some (.tau, { c with status := .ready })
