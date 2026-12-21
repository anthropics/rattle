-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Label
public import X86.Machine.Shootdown
public import X86.Machine.Timers

/-! Every step the machine can take. A processor starts an instruction, answers its requests one at
a time, and installs the new registers. Where an answer comes from outside, the processor's rule
allows any value and names it in its event; the step happens only if memory or the platform serves
that event. Processors, memory and devices interleave arbitrarily. Paging reads the saved registers,
so a change to its controls counts once it is saved. The memory system `M` is a parameter, which
`machine` sets to `x86Memory`. -/

@[expose] public section
namespace X86

/-! ## How each request is answered -/

namespace Processor
variable (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool)

/-- Processor `c` answers a request, with the event it shows and its state after. -/
inductive Answer (c : Processor) : (q : Req) → q.Ans → ProcessorEvent → Processor → Prop
  | any {bound v : Nat} (within : v ≤ bound) : Answer c (.any bound) v .tau c
  | choice {d : Choice} {b : Bool} (ok : (p d).admits b) :
      Answer c (.choice d) b .tau c
  | translate {la : Bits 64} {acc : Access} {e : Option MemEvent} {a : Translation} {m : Mmu}
      (answer : c.mmu.Translate p cpu isRam c.regs.paging (.linear la acc) e a m) :
      Answer c (.translate la acc) a (.ofTranslation e) { c with mmu := m }
  | translatePhysical {x : PAddr} {kind : AccessKind} {e : Option MemEvent} {a : Translation}
      {m : Mmu} (answer : c.mmu.Translate p cpu isRam c.regs.paging (.physical x kind) e a m) :
      Answer c (.translatePhysical x kind) a (.ofTranslation e) { c with mmu := m }
  | fetch {loc : Loc} {b : Option (List Byte)} : Answer c (.fetch loc) b (.memory (.fetch loc b)) c
  | load {loc : Loc} {v : loc.Value} : Answer c (.load loc) v (.memory (.load (loc.place v))) c
  | store {kind : StoreKind} {bytes : Bytes} :
      Answer c (.store kind bytes) () (.memory (.store kind bytes)) c
  | rmw {who : RmwKind} {loc : Loc} {f : loc.Value → loc.Value} {old : loc.Value} :
      Answer c (.rmw who loc f) old (.memory (.rmw who (loc.change old (f old)))) c
  | fence {f : Fence} : Answer c (.fence f) () (.memory (.fence f)) c
  | persist {f : Regs → Regs} : Answer c (.persist f) () .tau { c with regs := f c.regs }
  | changeTlb {v : TlbOp} : Answer c (.changeTlb v) () .tau (c.changeTlb v)
  | readApic : Answer c .readApic c.apic .tau c
  | writeApic {f : Apic → Apic} : Answer c (.writeApic f) () .tau { c with apic := f c.apic }
  | platform {q : PlatformReq} {a : q.Ans} : Answer c (.platform q) a (.platform q a) c
  | virt {q : VirtReq} : Answer c (.virt q) (c.answerVirt isRam q) .tau c

/-! ## Steps of one processor -/

inductive Step (c : Processor) : ProcessorEvent → Processor → Prop
  -- ## Executing
  /-- Begin the next instruction. -/
  | start (ready : c.status = .ready) : Step c .tau (c.enter isa cpu .instruction)
  /-- Answer the request it waits for. -/
  | answer {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {e : ProcessorEvent}
      {c' : Processor} (asking : c.status = .running entry (.ask q k))
      (answer : Answer p cpu isRam c q a e c') :
      Step c e
        { c' with status := .running entry (k a)
                  readAhead := c.readAhead.bind (·.after c.regs.paging e.isWalkUpdate q) }
  /-- Answer the request with bytes that were read ahead. -/
  | answerEarly {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {e : MemEvent}
      {x : ReadAhead} (asking : c.status = .running entry (.ask q k)) (held : c.readAhead = some x)
      (answer : x.answer q = some (a, e)) :
      Step c (.early e) { c with status := .running entry (k a), readAhead := some x.pop }
  /-- Finish, and save the new registers. -/
  | commit {entry : EntryPoint} {r : Regs} (finished : c.status = .running entry (.ret r)) :
      Step c (.commit entry r) { c with regs := r, status := .ready }
  /-- Finish by halting, shutting down, or waiting for an event or a startup signal. -/
  | stop {entry : EntryPoint} {s : Stop} (stopping : c.status = .running entry (.exit (.stop s))) :
      Step c (.commit entry c.regs) { c with status := .stopped s }
  /-- Go on from the saved registers. -/
  | resume {entry : EntryPoint} (resuming : c.status = .running entry (.exit .resume)) :
      Step c (.commit entry c.regs) { c with status := .ready, readAhead := none }
  /-- A wait may end at any time. -/
  | wake {masked : Bool} (waiting : c.status = .stopped (.waiting masked)) :
      Step c .tau { c with status := .ready }
  -- ## Exceptions and interrupts
  /-- Give up the computation and begin to deliver its exception. -/
  | raise {entry : EntryPoint} {e : Exception}
      (raised : c.status = .running entry (.exit (.raise e))) :
      Step c (.raise e) ({ c with readAhead := none }.enter isa cpu (.exception e))
  /-- Between computations, accept an interrupt, INIT or a startup signal. -/
  | interrupt {e : Accepted} {a : Apic}
      (admitted : c.status.accepts e) (accepted : Accept p c.regs c.apic e a) :
      Step c (.interrupt e)
        ({ c with apic := a, readAhead := none }.enter isa cpu (.accepted e c.status.stop?))
  /-- A message reaches the interrupt controller. -/
  | receive {m : ApicSignal} : Step c (.receive m) { c with apic := c.apic.receive m }
  /-- A startup signal is lost while INIT is pending, but not in a VMX guest, since one that waits
  for the signal blocks INIT. SDM 3C 28.2. -/
  | lose {page : Bits 8} (allowed : p.allows .startupLost)
      (early : c.apic.initPending && !c.regs.virt.inVmxGuest) :
      Step c (.receive (.sipi page)) c
  -- ## Speculation
  /-- Read or mark a page-table entry unasked. -/
  | walk {e : MemEvent} {m : Mmu} (fill : c.mmu.Fill p cpu c.regs.paging e m) :
      Step c (.speculative e) { c with mmu := m }
  /-- Mark a page dirty for a write that still waits for its translation. Early reads survive a mark
  in the second table of a guest. -/
  | setDirty {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {x : Lookup} {e : MemEvent}
      {nested : Bool} {m : Mmu} (asking : c.status = .running entry (.ask q k))
      (marked : c.mmu.SetDirty p cpu c.regs.paging x nested e m) (lookup : q.lookup = some x) :
      Step c (.speculative e) { c with mmu := m, readAhead := if nested then c.readAhead else none }
