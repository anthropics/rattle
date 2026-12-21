



























         (.accepted y.1 c.status.stop?))
        && (m.unsettled i loc || stale.any (·.streamed)))) m
        && (s.processors.get x.target).bystander x
        && shootdownOrdered cfg s x x.issuer)
        && shootdownOrdered cfg s x x.target)
        (who.noticed changes))
       Processor.enter { c with apic := y.2, readAhead := none } isa cpu
       { c with guestTlb := y.2, readAhead := if a.isNested then c.readAhead else none })
      (!(s.processors.get x.target).status.asking && shootdownOrdered cfg s x x.issuer
      ((m.land (i.isProcessor && who == .lock) (newBytes changes)).noteWrites i .plain
      ((m.view i).holds bytes || (p.allows (Memory.skipChoice faults) && m.contents.holds bytes)) m
      (.interrupt y.1,
      (.receive (.sipi page), c)
      (.shootdown x, Machine.shootdown { s with mem := m } x rest)
      (.shootdown x, s.splitShootdown x rest)
      (.shootdown x, { s with platform.shootdowns := rest })
      (.speculative (.prefetch a), c)
      (.speculative y.1,
      (.speculative y.1, { c with mmu := y.2.1, readAhead := some y.2.2 })
      (cfg.profile.allows ((s.processors.get x.target).skippedUnder x.request)
      (cfg.profile.allows .invlpgbSplits && !x.expired && shootdownOrdered cfg s x x.issuer)
      (m.afterFetch i (held.take k) (held.drop (k + 1)))
      (m.land (noticed := false) (newBytes changes))
      let y ← Tlb.translate p cpu isRam c.regs.paging la acc c.tlb x.entry x.lookup
      pure (y.2.1, .ofTranslation y.1, { c with tlb := y.2.2 })
      { s with platform.inFlight := sent.take k ++ sent.drop (k + 1) }
      || (b == none && p.allows .staleOwnCode && stale.any (·.rewritten))
      || (b == none && p.allows .streamedCodeMissed
    ((m.land i.isProcessor e.bytes).setBuffer i (q.take k ++ q.drop (k + 1)))
    (.evict, { c with guestTlb.linear := c.guestTlb.linear.eraseIdx k })
    (.evict, { c with guestTlb.nested := c.guestTlb.nested.eraseIdx k })
    (c : Processor) :
    (k : Nat) → Option (Memory π)
    (m.land i.isProcessor e.bytes)
    (q : PlatformReq) → q.Ans → Option (Platform n)
    (q : Req) → Option (q.Ans × ProcessorEvent × Processor)
    (x : Oracle) (q : Lookup) : Option (Translation × ProcessorEvent × Processor) := do
    (x : Oracle) : Status → Option (ProcessorEvent × Processor)
    guardThen
    guardThen
    guardThen
    guardThen
    guardThen (!c.regs.virt.inGuest) (.speculative y.1, { c with tlb := y.2 })
    guardThen (!c.regs.virt.inGuest) (.speculative y.1, { c with tlb := y.2, readAhead := none })
    guardThen (!x.rewritten && loc == Bytes.loc bytes && b == some (bytes.map (·.2)))
    guardThen ((p.allows .patchUndefined && patched)
    guardThen (c.status.accepts y.1)
    guardThen (k <ᵇ c.tlb.length) (.evict, { c with tlb := c.tlb.take k ++ c.tlb.drop (k + 1) })
    guardThen (m.canRmw p i (changes.map (·.addr)) who && m.contents.holds (oldBytes changes))
    guardThen (m.canWalkUpdate p i (changes.map (·.addr)) && m.contents.holds (oldBytes changes))
    guardThen (p.allows .loadPassesWalk)
    guardThen (p.allows .staleCode && c.mmu.mayHoldCode p isRam c.regs.paging a)
    guardThen (p.allows .startupLost && (c.apic.initPending && !c.regs.virt.inVmxGuest))
    guardThen (sent[k]? == some (i, m) && Platform.mayArrive cfg (sent.take k) i m)
    guardThen c.regs.virt.inGuest
    guardThen c.regs.virt.inGuest (.speculative y.1, { c with guestTlb := y.2 })
    if c.regs.virt.inGuest then lookUpForGuest p cpu isRam c x (.linear la acc) else do
    let ahead := c.readAhead.bind (·.after c.regs.paging y.2.1.isWalkUpdate q)
    let bytes := x.bytes.take loc.length
    let held := m.prefetched.get i
    let m ← shootdownPrefetch cfg s x.target keepCode
    let old := Bits.ofNat (8 * loc.length) x.number
    let patched := b == m.fetched i loc || (b == none && stale.any (!·.rewritten))
    let rest := s.platform.shootdowns.take k ++ s.platform.shootdowns.drop (k + 1)
    let rest := s.platform.shootdowns.take k ++ s.platform.shootdowns.drop (k + 1)
    let rest := s.platform.shootdowns.take k ++ s.platform.shootdowns.drop (k + 1)
    let sent := s.platform.inFlight
    let stale := loc.flatMap (m.stale i)
    let t ← serve cfg s i k y.1
    let v := Bits.ofNat (8 * loc.length) x.number
    let x ← (← lookingUp c.status).linear?
    let x ← c.readAhead
    let x ← held[k]?
    let x ← s.platform.shootdowns[k]?
    let x ← s.platform.shootdowns[k]?
    let x ← s.platform.shootdowns[k]?
    let x ← translating c.status
    let y ← accept p c.regs c.apic a
    let y ← answer p cpu isRam c x q
    let y ← answeredEarly x c.status
    let y ← GuestTlb.fill p cpu c.regs.paging c.guestTlb entry a
    let y ← GuestTlb.setDirty p cpu c.regs.paging c.guestTlb entry (← lookingUp c.status) a
    let y ← ReadAhead.step p cpu isRam c.regs.paging x.1 x.2 c.mmu c.readAhead a
    let y ← stepProcessor isa cfg.profile (cfg.cpu i) cfg.isRam (s.processors.get i) a
    let y ← Tlb.fill p cpu c.regs.paging c.tlb entry a
    let y ← Tlb.setDirty p cpu c.regs.paging x.1 x.2 c.tlb entry j k
    ProcessorAction → Option (ProcessorEvent × Processor)
    pure (.device d e, { s with mem := ← serveMemory cfg.profile s.mem (.device d) 0 e.event })
    pure (.early y.1, { c with status := y.2, readAhead := some x.pop })
    pure (.processor i y.1, { t with processors := s.processors.set i y.2 })
    pure (y.2.1, { y.2.2 with status := .running entry (k y.1), readAhead := ahead })
    pure { s with mem := ← serveMemory cfg.profile s.mem (.processor i) k e }
    some (.commit entry c.regs, { c with status := .ready, readAhead := none })
    some (.deviceInterrupt m, { s with platform := s.platform.post (Platform.targets cfg m) })
    some (.raise e, Processor.enter { c with readAhead := none } isa cpu (.exception e))
    some (old, .memory (.rmw who (loc.change old (f old))), c)
    some (v, .memory (.load (loc.place v)), c)
    { x with number := ((s.mem.view (.processor i)).read (8 * loc.length) loc).toNat }
  /-- `k` is the position of a received message, or says how a fetch is served. -/
  code : Option (List Byte)
  entry : PageEntry
  flag : Bool
  guardThen ((q.take k).all (e.passes p) && p.allows .repeatedStores && e.isWrite .string)
  guardThen ((q.take k).all (e.passes p))
  let e ← q[k]?
  let e ← q[k]?
  let q := m.buffer.get i
  let q := m.buffer.get i
  let y ← GuestTlb.translate p cpu isRam c.regs.paging c.guestTlb x.entry q x.lookup
  lookup : TranslateOracle
  number : Nat
  pure (y.2.1, .ofTranslation y.1, { c with guestTlb := y.2.2 })
  register : Option (Bits 64)
  s.mem.drained (.processor i) || cfg.profile.allows (x.passing i)
  | .answerEarly => do
  | .any bound => guardThen (x.number ≤ᵇ bound) (x.number, .tau, c)
  | .changeTlb v => some ((), .tau, c.changeTlb v)
  | .choice d => guardThen ((p d).admits x.flag) (x.flag, .tau, c)
  | .clock => x.number
  | .clock, time => guardThen (time == s.time.get i) s
  | .device d e => do
  | .deviceInterrupt m =>
  | .eoi _, _ | .portIn _, _ | .portOut _ _, _ | .random, _ => some s
  | .evict k =>
  | .evictLinear k => guardThen (k <ᵇ c.guestTlb.linear.length)
  | .evictNested k => guardThen (k <ᵇ c.guestTlb.nested.length)
  | .execute x => execute isa p cpu isRam c x c.status
  | .fence (.buffered k) => some (m.enqueue i (.fence k))
  | .fence .discardPrefetch => some (m.setPrefetched i [])
  | .fence .discardRewritten => some (m.dropRewritten i)
  | .fence .drain => guardThen (m.drained i) m
  | .fence .lfence => guardThen (!m.fenced i) m
  | .fence f => some ((), .memory (.fence f), c)
  | .fetch loc => some (x.code, .memory (.fetch loc x.code), c)
  | .fetch loc => { x with code := s.mem.fetched (.processor i) loc }
  | .fetch loc b => serveFetch p m i loc b k
  | .guestSetDirty entry a => do
  | .guestWalk entry a => do
  | .interrupt a => do
  | .invlpgb _ | .writeMsr _ _ | .ipi _ | .eoi _ | .portOut _ _ => ()
  | .invlpgb f, _ => some (s.startShootdown i f)
  | .ipi m, _ => some (s.post (Platform.targets cfg m))
  | .lease e => do some (.speculative e, ← c.useLease e)
  | .load bytes => guardThen (m.canLoad p i bytes.loc && (m.view i).holds bytes) m
  | .load loc =>
  | .load loc =>
  | .lose page =>
  | .memory e | .speculative e => do
  | .persist f => some ((), .tau, { c with regs := f c.regs })
  | .platform (.readMsr index) => { x with register := s.platform.getMsr cfg i index }
  | .platform .clock => { x with number := s.platform.time.get i }
  | .platform .tlbsync => { x with flag := s.platform.shootdownPending i }
  | .platform q => some (platformAnswer x q, .platform q (platformAnswer x q), c)
  | .platform q a => do return { s with platform := ← servePlatform cfg s.platform i q a }
  | .portIn port => Bits.ofNat port.width.size.bits x.number
  | .prefetch a =>
  | .prefetch a => some (m.addPrefetched i a)
  | .processor i a k => do
  | .propagate a k => do return (.memory a, { s with mem := ← propagate cfg.profile s.mem a k })
  | .readAhead a => do
  | .readApic => some (c.apic, .tau, c)
  | .readMsr _ | .random => x.register
  | .readMsr index, v => guardThen (v == s.getMsr cfg i index) s
  | .ready => some (.tau, c.enter isa cpu .instruction)
  | .receive m =>
  | .receive m => some (.receive m, { c with apic := c.apic.receive m })
  | .repeatStore a k => do return (.memory a, { s with mem := ← repeatStore cfg.profile s.mem a k })
  | .rmw _ loc _ => { x with number := (s.mem.contents.read (8 * loc.length) loc).toNat }
  | .rmw who changes =>
  | .rmw who loc f =>
  | .running _ (.ask (.translate la acc) _) => some (la, acc)
  | .running _ (.ask q _) => q.lookup
  | .running _ (.exit (.raise e)) =>
  | .running entry (.ask q k) => (x.answer q).map fun y => (y.2, .running entry (k y.1))
  | .running entry (.ask q k) => do
  | .running entry (.exit (.stop s)) => some (.commit entry c.regs, { c with status := .stopped s })
  | .running entry (.exit .resume) =>
  | .running entry (.ret r) => some (.commit entry r, { c with regs := r, status := .ready })
  | .setDirty entry j k => do
  | .shootdown k keepCode => do
  | .skipShootdown k => do
  | .splitShootdown k => do
  | .stopped (.waiting _) => some (.tau, { c with status := .ready })
  | .store kind bytes => some ((), .memory (.store kind bytes), c)
  | .store kind bytes => some ((m.enqueue i (.write kind bytes)).noteWrites i kind bytes.loc)
  | .succ (.succ k) => do
  | .succ .zero =>
  | .tau | .commit _ _ | .raise _ | .interrupt _ | .early _ | .evict => some s
  | .tick i => some (.tick i, { s with platform := s.platform.tick i })
  | .timer i which => some (.timer i which, s.timerStep i which)
  | .tlbsync => x.flag
  | .tlbsync, pending => guardThen (pending == s.shootdownPending i) s
  | .translate la acc =>
  | .translatePhysical a kind => lookUpForGuest p cpu isRam c x (.physical a kind)
  | .virt q => some (c.answerVirt isRam q, .tau, c)
  | .walk entry a => do
  | .walkRead faults bytes =>
  | .walkUpdate changes =>
  | .writeApic f => some ((), .tau, { c with apic := f c.apic })
  | .writeMsr index v, _ => some (s.setMsr cfg i index v)
  | .zero => guardThen (b == m.fetched i loc) (m.afterFetch i [] (m.prefetched.get i))
  | _ => none
  | _ => none
  | _ => none
  | _ => none
  | _ => x
  | answerEarly
  | device (d : Nat) (e : DeviceAccess)
  | deviceInterrupt (m : ApicMessage)
  | evict (k : Nat)
  | evictLinear (k : Nat)
  | evictNested (k : Nat)
  | execute (reply : Oracle)
  | false => some (s.mem.setPrefetched (.processor i) [])
  | guestSetDirty (entry : PageEntry) (a : GuestDirtyOracle)
  | guestWalk (entry : PageEntry) (a : GuestFillOracle)
  | interrupt (a : AcceptOracle)
  | lease (e : MemEvent)
  | lose (page : Bits 8)
  | prefetch (a : PAddr)
  | processor (i : Fin n) (a : ProcessorAction) (k : Nat)
  | propagate (a : Agent (Fin n)) (k : Nat)
  | readAhead (a : ReadAheadOracle)
  | receive (s : ApicSignal)
  | repeatStore (a : Agent (Fin n)) (k : Nat)
  | setDirty (entry : PageEntry) (old table : Nat)
  | shootdown (k : Nat) (keepCode : Bool)
  | skipShootdown (k : Nat)
  | splitShootdown (k : Nat)
  | tick (i : Fin n)
  | timer (i : Fin n) (which : TimerKind)
  | true => guardThen (cfg.profile.allows .invlpgbKeepsCode) s.mem
  | walk (entry : PageEntry) (a : FillOracle)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! An executable form of the step relation. An `Action` resolves all the nondeterminism of one
/-- 0: from memory, dropping the copies that cannot fail a fetch. 1: from memory or failing, with
/-- An answer for each kind of request. -/
/-- Fill in the parts of an oracle that memory and the platform determine. -/
@[expose] public section
all copies kept. Otherwise from copy `k - 2`. `Memory.Serve` has the sources. -/
def answer (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor) (x : Oracle) :
def answeredEarly (x : ReadAhead) : Status → Option (MemEvent × Status)
def complete (i : Fin n) (x : Oracle) : Req → Oracle
def execute (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor)
def lookingUp : Status → Option Lookup
def lookUpForGuest (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor)
def next : Action n → Option (Label n × X86Machine n)
def platformAnswer (x : Oracle) : (q : PlatformReq) → q.Ans
def propagate (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : Option (Memory π) := do
def repeatStore (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : Option (Memory π) := do
def serve (i : Fin n) (k : Nat) : ProcessorEvent → Option (X86Machine n)
def serveFetch (p : Profile) (m : Memory π) (i : Agent π) (loc : Loc) (b : Option (List Byte)) :
def serveMemory (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : MemEvent → Option (Memory π)
def servePlatform (cfg : Config n) (s : Platform n) (i : Fin n) :
def shootdownOrdered (x : PendingShootdown n) (i : Fin n) : Bool :=
def shootdownPrefetch (i : Fin n) : (keepCode : Bool) → Option (Memory (Fin n))
def stepProcessor (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool)
def translating : Status → Option (Bits 64 × Access)
end
end Interp
end X86
inductive Action (n : Nat)
inductive ProcessorAction
module
namespace Interp
namespace X86
public import X86.Exec.EarlyReads
public import X86.Machine.Step
section
step, including a guess at what memory will answer; `next` checks it and computes the step. -/
structure Oracle where
variable (isa : Isa) (cfg : Config n) (s : X86Machine n)
variable {n : Nat}
variable {π : Type} [DecidableEq π]
