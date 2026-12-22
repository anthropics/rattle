




























      some { c with status := .running .instruction (.exit (.stuck .controlBlock)) }
    else []
    else none
    else none
    if c.leases.any (·.admits y.addr) then some { c with regs.virt := virt }
    if c.leases.any (·.brokenBy bytes) then
    if c.regs.virt.inGuest || (c.regs.cpl == ring0 && !c.regs.virt.isBare) then c.regs.virt.leases
    let virt := { c.regs.virt with leases := c.leases.map (·.afterWrite y) }
  /-- A cached walk is dropped. -/
  /-- A request to the platform, with its answer. -/
  /-- An access the hardware makes unasked. -/
  /-- Bytes read earlier take the place of this access. -/
  /-- The registers as last saved. A fault restores them, and paging and `Accept` read them. -/
  /-- The response to an exception just raised. A pending INIT may replace a single-step trap. -/
  /-- The response to an interrupt, which may have ended a stop. -/
  /-- What began at `entry` ends, and `r` is saved. The processor may then stop, as after HLT, a
  /-- What began ends in an exception. -/
  /-- What was read ahead of a page walk. -/
  apic : Apic
  match c.status with
  readAhead : Option ReadAhead
  regs : Regs
  status : Status
  triple fault or INIT. Each round of a repeated instruction and each refetch also commits. -/
  { c with mmu := c.mmu.change c.regs.paging v }
  { c with status := .running entry (isa cpu c.regs entry) }
  | .caches asid => c.guestTlb.linear.any (·.1.asid == asid)
  | .evict => none
  | .halted, x | .waiting _, x => x != .sipi
  | .isRam a => isRam a
  | .load bytes =>
  | .logged => c.guestTlb.log
  | .memory (.walkUpdate _) => true
  | .memory _ | .platform _ _ | .receive _ | .speculative _ => false
  | .memory e | .speculative e => some e
  | .notify _ => ()
  | .ready | .running _ _ => none
  | .ready, .diverted x => [.init, .nmi, .interrupt, .doorbell].contains x
  | .ready, .ignoredInit | .ready, .sipi _ | .running _ _, _ => false
  | .ready, .init | .ready, .deliver _ | .ready, .user => true
  | .rmw .implicit [y] =>
  | .running _ (.ask _ _) => true
  | .running _ _ => []
  | .shutdown, .deliver e => e.isNmi
  | .shutdown, x => [.init, .nmi, .virtualNmi, .preemption].contains x
  | .speculative _ | .early _ | .evict => false
  | .stopped s => some s
  | .stopped s, e => s.accepts e
  | .tau | .commit _ _ | .raise _ | .interrupt _ | .early _ | .evict => true
  | .tau | .memory _ | .platform _ _ | .receive _ | .commit _ _ | .raise _ | .interrupt _
  | .tau | .platform _ _ | .receive _ | .commit _ _ | .raise _ | .interrupt _ | .early _
  | .translate la acc => some (.linear la acc)
  | .translatePhysical a kind => some (.physical a kind)
  | .unflushed => c.guestTlb.clashes c.regs.paging
  | .waitForSipi, .deliver _ | _, .user | _, .ignoredInit | _, .sipi _ => false
  | .waitForSipi, .sipi _ | .shutdown, .ignoredInit => true
  | .waitForSipi, x => x == .sipi
  | _ =>
  | _ => false
  | _ => none
  | _ => none
  | _, .init | .halted, .deliver _ | .waiting _, .deliver _ => true
  | accepted (e : Accepted) (stopped : Option Stop)
  | commit (entry : EntryPoint) (r : Regs)
  | early (e : MemEvent)
  | evict
  | exception (e : Exception)
  | instruction
  | interrupt (e : Accepted)
  | memory (e : MemEvent)
  | none => .tau
  | platform (q : PlatformReq) (a : q.Ans)
  | raise (e : Exception)
  | ready
  | receive (m : ApicSignal)
  | running (entry : EntryPoint) (rest : Prog Regs)
  | s, .diverted x => s.endedBy x
  | some e => .memory e
  | speculative (e : MemEvent)
  | stopped (s : Stop)
  | tau
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Events -/
/-! ## State -/
/-! ## Translations and virtual machines -/
/-! ## When an interrupt is let in -/
/-! The state of one logical processor, and the events it exchanges with memory and the platform.
/-- An instruction set: what a processor with these registers does at each entry point. -/
/-- The events for guest mode that end a stop. SDM 3C 29.7.2. -/
/-- The leases that the processor may use now: only between instructions, and only in a guest or
/-- The processor has requests left to make. -/
/-- Two accesses may come unasked. An implicit write to a leased byte updates the lease. A load that
/-- What a processor begins. -/
/-- Whether the event is let in. Between instructions only the listed events are handed to guest
@[expose] public section
abbrev Isa := CpuModel → Regs → EntryPoint → Prog Regs
def answerVirt (c : Processor) (isRam : PAddr → Bool) : (q : VirtReq) → q.Ans
def changeTlb (c : Processor) (v : TlbOp) : Processor :=
def leases (c : Processor) : List Lease :=
def Processor.enter (c : Processor) (isa : Isa) (cpu : CpuModel) (entry : EntryPoint) : Processor :=
def ProcessorEvent.access : ProcessorEvent → Option MemEvent
def ProcessorEvent.isLocal : ProcessorEvent → Bool
def ProcessorEvent.isWalkUpdate : ProcessorEvent → Bool
def ProcessorEvent.ofTranslation : Option MemEvent → ProcessorEvent
def Req.lookup : Req → Option Lookup
def Status.accepts : Status → Accepted → Bool
def Status.asking : Status → Bool
def Status.stop? : Status → Option Stop
def Stop.accepts : Stop → Accepted → Bool
def Stop.endedBy : Stop → Arrival → Bool
def useLease (c : Processor) : MemEvent → Option Processor
end Processor
end X86
finds leased bytes changed leaves the processor stuck. SDM 3C 27.11, APM 2 15.5.1. -/
in the kernel of an Intel host. -/
inductive EntryPoint
inductive ProcessorEvent
inductive Status
Its rules are in `Step`. -/
mode, whose virtual events and timer wait for the start of the next instruction. -/
module
namespace Processor
namespace X86
public import X86.Machine.Accept
public import X86.Machine.Prog
public import X86.Machine.ReadAhead
structure Processor extends mmu : Mmu where
