



















                  readAhead := c.readAhead.bind (·.after c.regs.paging e.isWalkUpdate q) }
        ({ c with apic := a, readAhead := none }.enter isa cpu (.accepted e c.status.stop?))
        { c' with status := .running entry (k a)
      (access : e.access = some x) (served : M s.mem (.processor i, some x) m) :
      (admitted : c.status.accepts e) (accepted : Accept p c.regs c.apic e a) :
      (allowed : cfg.profile.allows ((s.processors.get x.target).skippedUnder x.request))
      (allowed : cfg.profile.allows .invlpgbSplits) (first : x.expired = false)
      (answer : Answer p cpu isRam c q a e c') :
      (answer : c.mmu.Translate p cpu isRam c.regs.paging (.linear la acc) e a m) :
      (answer : x.answer q = some (a, e)) :
      (asking : c.status = .running entry (.ask (.translate la acc) k))
      (between : (s.processors.get x.target).status.asking = false)
      (bystander : (s.processors.get x.target).bystander x)
      (code : c.mmu.mayHoldCode p isRam c.regs.paging a) :
      (code : ShootdownPrefetch cfg M s.mem x.target m) :
      (early : c.apic.initPending && !c.regs.virt.inVmxGuest) :
      (inTurn : Platform.mayArrive cfg before i m) :
      (issuer : ShootdownOrdered cfg M s x x.issuer) (target : ShootdownOrdered cfg M s x x.target)
      (issuer : ShootdownOrdered cfg M s x x.issuer) :
      (issuer : ShootdownOrdered cfg M s x x.issuer) :
      (marked : c.mmu.SetDirty p cpu c.regs.paging x nested e m) (lookup : q.lookup = some x) :
      (raised : c.status = .running entry (.exit (.raise e))) :
      (sent : s.platform.inFlight = before ++ (i, m) :: after)
      (sent : s.platform.shootdowns = before ++ x :: after)
      (sent : s.platform.shootdowns = before ++ x :: after)
      (sent : s.platform.shootdowns = before ++ x :: after)
      (served : Platform.Serve cfg s.platform i q a t) :
      (served : Serve cfg M s i e t) :
      (step : Processor.Step isa cfg.profile (cfg.cpu i) cfg.isRam (s.processors.get i) e c)
      (step : ReadAhead.Step p cpu isRam c.regs.paging la acc c.mmu c.readAhead e m x) :
      Answer c (.choice d) b .tau c
      Answer c (.rmw who loc f) old (.memory (.rmw who (loc.change old (f old)))) c
      Answer c (.store kind bytes) () (.memory (.store kind bytes)) c
      Answer c (.translate la acc) a (.ofTranslation e) { c with mmu := m }
      Answer c (.translatePhysical x kind) a (.ofTranslation e) { c with mmu := m }
      Serve i (.writeMsr index v) () (setMsr cfg s i index v)
      Serve s i (.platform q a) { s with platform := t }
      Serve s i (.receive m) { s with platform.inFlight := before ++ after }
      Serve s i e { s with mem := m }
      Step c (.commit entry c.regs) { c with status := .ready, readAhead := none }
      Step c (.commit entry c.regs) { c with status := .stopped s }
      Step c (.commit entry r) { c with regs := r, status := .ready }
      Step c (.early e) { c with status := .running entry (k a), readAhead := some x.pop }
      Step c (.interrupt e)
      Step c (.raise e) ({ c with readAhead := none }.enter isa cpu (.exception e))
      Step c (.receive (.sipi page)) c
      Step c (.speculative (.prefetch a)) c
      Step c (.speculative e) c'
      Step c (.speculative e) { c with mmu := m }
      Step c (.speculative e) { c with mmu := m, readAhead := if nested then c.readAhead else none }
      Step c (.speculative e) { c with mmu := m, readAhead := some x }
      Step c .tau { c with status := .ready }
      Step c e
      Step s (.device d e) { s with mem := m }
      Step s (.deviceInterrupt m) { s with platform := s.platform.post (Platform.targets cfg m) }
      Step s (.memory a) { s with mem := m }
      Step s (.processor i e) { t with processors := s.processors.set i c }
      Step s (.shootdown x) (s.splitShootdown x (before ++ after))
      Step s (.shootdown x) ({ s with mem := m }.shootdown x (before ++ after))
      Step s (.shootdown x) { s with platform.shootdowns := before ++ after }
      {c' : Processor} (asking : c.status = .running entry (.ask q k))
      {e : MemEvent} {m : Mmu} {x : ReadAhead} (allowed : p.allows .loadPassesWalk)
      {m : Mmu} (answer : c.mmu.Translate p cpu isRam c.regs.paging (.physical x kind) e a m) :
      {nested : Bool} {m : Mmu} (asking : c.status = .running entry (.ask q k))
      {x : ReadAhead} (asking : c.status = .running entry (.ask q k)) (held : c.readAhead = some x)
  -- ## Exceptions and interrupts
  -- ## Executing
  -- ## Speculation
  /-- A device reads or writes memory. -/
  /-- A device sends an interrupt. -/
  /-- A message reaches the interrupt controller. -/
  /-- A processor carries out a broadcast invalidation, while no request is open. -/
  /-- A processor steps, and its event is served. -/
  /-- A processor that the shootdown does not concern goes on undisturbed. -/
  /-- A startup signal is lost while INIT is pending, but not in a VMX guest, since one that waits
  /-- A timer of processor `i` counts down or fires. -/
  /-- A wait may end at any time. -/
  /-- Answer the request it waits for. -/
  /-- Answer the request with bytes that were read ahead. -/
  /-- Begin the next instruction. -/
  /-- Between computations, accept an interrupt, INIT or a startup signal. -/
  /-- Copy a byte of code before it is needed. -/
  /-- Finish by halting, shutting down, or waiting for an event or a startup signal. -/
  /-- Finish, and save the new registers. -/
  /-- Forget a cached translation. -/
  /-- Give up the computation and begin to deliver its exception. -/
  /-- Go on from the saved registers. -/
  /-- Mark a page dirty for a write that still waits for its translation. Early reads survive a mark
  /-- Memory steps by itself. -/
  /-- Read ahead while a translation is awaited. -/
  /-- Read or mark a page-table entry unasked. -/
  /-- The translations expire first, and the rest follows in a second step. -/
  /-- Time passes for one processor. -/
  /-- Touch a control structure of a virtual machine. -/
  for the signal blocks INIT. SDM 3C 28.2. -/
  in the second table of a guest. -/
  Machine.Step isa cfg (x86Memory cfg.profile)
  | alone {e : ProcessorEvent} (isLocal : e.isLocal) : Serve s i e s
  | answer {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {e : ProcessorEvent}
  | answerEarly {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {e : MemEvent}
  | any {bound v : Nat} (within : v ≤ bound) : Answer c (.any bound) v .tau c
  | changeTlb {v : TlbOp} : Answer c (.changeTlb v) () .tau (c.changeTlb v)
  | choice {d : Choice} {b : Bool} (ok : (p d).admits b) :
  | clock : Serve i .clock (s.time.get i) s
  | commit {entry : EntryPoint} {r : Regs} (finished : c.status = .running entry (.ret r)) :
  | device {d : Nat} {e : DeviceAccess} {m : Mem} (served : M s.mem (.device d, some e.event) m) :
  | deviceInterrupt {m : ApicMessage} :
  | eoi {vector : Bits 8} : Serve i (.eoi vector) () s
  | evict {m : Mmu} (evicted : c.mmu.Evict m) : Step c .evict { c with mmu := m }
  | fence {f : Fence} : Answer c (.fence f) () (.memory (.fence f)) c
  | fetch {loc : Loc} {b : Option (List Byte)} : Answer c (.fetch loc) b (.memory (.fetch loc b)) c
  | interrupt {e : Accepted} {a : Apic}
  | invlpgb {f : TlbFlush} : Serve i (.invlpgb f) () (s.startShootdown i f)
  | ipi {m : ApicMessage} : Serve i (.ipi m) () (s.post (targets cfg m))
  | lease {e : MemEvent} {c' : Processor} (used : c.useLease e = some c') :
  | load {loc : Loc} {v : loc.Value} : Answer c (.load loc) v (.memory (.load (loc.place v))) c
  | lose {page : Bits 8} (allowed : p.allows .startupLost)
  | memory {a : Agent (Fin n)} {m : Mem} (step : M s.mem (a, none) m) :
  | memory {e : ProcessorEvent} {x : MemEvent} {m : Mem}
  | persist {f : Regs → Regs} : Answer c (.persist f) () .tau { c with regs := f c.regs }
  | platform {q : PlatformReq} {a : q.Ans} : Answer c (.platform q) a (.platform q a) c
  | platform {q : PlatformReq} {a : q.Ans} {t : Platform n}
  | portIn {port : Port} {v : port.Value} : Serve i (.portIn port) v s
  | portOut {port : Port} {v : port.Value} : Serve i (.portOut port v) () s
  | prefetch {a : PAddr} (allowed : p.allows .staleCode)
  | processor {i : Fin n} {e : ProcessorEvent} {c : Processor} {t : Machine n Mem}
  | raise {entry : EntryPoint} {e : Exception}
  | random {v : Option (Bits 64)} : Serve i .random v s
  | readAhead {entry : EntryPoint} {la : Bits 64} {acc : Access} {k : Translation → Prog Regs}
  | readApic : Answer c .readApic c.apic .tau c
  | readMsr {index : Bits 32} : Serve i (.readMsr index) (getMsr cfg s i index) s
  | receive (before after : List (Fin n × ApicSignal)) {m : ApicSignal}
  | receive {m : ApicSignal} : Step c (.receive m) { c with apic := c.apic.receive m }
  | resume {entry : EntryPoint} (resuming : c.status = .running entry (.exit .resume)) :
  | rmw {who : RmwKind} {loc : Loc} {f : loc.Value → loc.Value} {old : loc.Value} :
  | setDirty {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {x : Lookup} {e : MemEvent}
  | shootdown (before after : List (PendingShootdown n)) {x : PendingShootdown n} {m : Mem}
  | skipShootdown (before after : List (PendingShootdown n)) {x : PendingShootdown n}
  | splitShootdown (before after : List (PendingShootdown n)) {x : PendingShootdown n}
  | start (ready : c.status = .ready) : Step c .tau (c.enter isa cpu .instruction)
  | stop {entry : EntryPoint} {s : Stop} (stopping : c.status = .running entry (.exit (.stop s))) :
  | store {kind : StoreKind} {bytes : Bytes} :
  | tick {i : Fin n} : Step s (.tick i) { s with platform := s.platform.tick i }
  | timer {i : Fin n} {which : TimerKind} : Step s (.timer i which) (s.timerStep i which)
  | tlbsync : Serve i .tlbsync (s.shootdownPending i) s
  | translate {la : Bits 64} {acc : Access} {e : Option MemEvent} {a : Translation} {m : Mmu}
  | translatePhysical {x : PAddr} {kind : AccessKind} {e : Option MemEvent} {a : Translation}
  | virt {q : VirtReq} : Answer c (.virt q) (c.answerVirt isRam q) .tau c
  | wake {masked : Bool} (waiting : c.status = .stopped (.waiting masked)) :
  | walk {e : MemEvent} {m : Mmu} (fill : c.mmu.Fill p cpu c.regs.paging e m) :
  | writeApic {f : Apic → Apic} : Answer c (.writeApic f) () .tau { c with apic := f c.apic }
  | writeMsr {index : Bits 32} {v : Bits 64} :
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## How each request is answered -/
/-! ## How the rest of the machine serves a processor's event -/
/-! ## Steps of one processor -/
/-! ## Steps of the machine -/
/-! Every step the machine can take. A processor starts an instruction, answers its requests one at
/-- Processor `c` answers a request, with the event it shows and its state after. -/
/-- The machine for an instruction set. -/
/-- What an event of processor `i` does outside it. -/
@[expose] public section
`machine` sets to `x86Memory`. -/
a time, and installs the new registers. Where an answer comes from outside, the processor's rule
allows any value and names it in its event; the step happens only if memory or the platform serves
def machine {n : Nat} (isa : Isa) (cfg : Config n) : Lts (Label n) (X86Machine n) :=
end Machine
end Platform
end Processor
end X86
inductive Answer (c : Processor) : (q : Req) → q.Ans → ProcessorEvent → Processor → Prop
inductive Serve (i : Fin n) : (q : PlatformReq) → q.Ans → Platform n → Prop
inductive Serve (s : Machine n Mem) (i : Fin n) : ProcessorEvent → Machine n Mem → Prop
inductive Step (c : Processor) : ProcessorEvent → Processor → Prop
inductive Step (s : Machine n Mem) : Label n → Machine n Mem → Prop
module
namespace Machine
namespace Platform
namespace Processor
namespace X86
public import X86.Machine.Label
public import X86.Machine.Shootdown
public import X86.Machine.Timers
so a change to its controls counts once it is saved. The memory system `M` is a parameter, which
that event. Processors, memory and devices interleave arbitrarily. Paging reads the saved registers,
variable (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool)
variable {n : Nat} (cfg : Config n) (s : Platform n)
variable {n : Nat} {Mem : Type} (isa : Isa) (cfg : Config n) (M : MemorySystem (Fin n) Mem)
