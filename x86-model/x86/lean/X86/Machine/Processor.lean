-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Prog
public import X86.Machine.Accept
public import X86.Machine.ReadAhead

/-! The state of one logical processor, and the events it exchanges with memory and the platform.
Its rules are in `Step`. -/

@[expose] public section
namespace X86

/-! ## State -/

/-- What a processor begins. -/
inductive EntryPoint
  | instruction
  /-- The response to an exception just raised. A pending INIT may replace a single-step trap. -/
  | exception (e : Exception)
  /-- The response to an interrupt, which may have ended a stop. -/
  | accepted (e : Accepted) (stopped : Option Stop)

/-- An instruction set: what a processor with these registers does at each entry point. -/
abbrev Isa := CpuModel → Regs → EntryPoint → Prog Regs

inductive Status
  | ready
  | stopped (s : Stop)
  | running (entry : EntryPoint) (rest : Prog Regs)

/-- The processor has requests left to make. -/
def Status.asking : Status → Bool
  | .running _ (.ask _ _) => true
  | _ => false

def Status.stop? : Status → Option Stop
  | .stopped s => some s
  | .ready | .running _ _ => none

structure Processor extends mmu : Mmu where
  /-- The registers as last saved. A fault restores them, and paging and `Accept` read them. -/
  regs : Regs
  status : Status
  apic : Apic
  /-- What was read ahead of a page walk. -/
  readAhead : Option ReadAhead

def Processor.enter (c : Processor) (isa : Isa) (cpu : CpuModel) (entry : EntryPoint) : Processor :=
  { c with status := .running entry (isa cpu c.regs entry) }

/-! ## Events -/

inductive ProcessorEvent
  | tau
  | memory (e : MemEvent)
  /-- A request to the platform, with its answer. -/
  | platform (q : PlatformReq) (a : q.Ans)
  | receive (m : ApicSignal)
  /-- What began at `entry` ends, and `r` is saved. The processor may then stop, as after HLT, a
  triple fault or INIT. Each round of a repeated instruction and each refetch also commits. -/
  | commit (entry : EntryPoint) (r : Regs)
  /-- What began ends in an exception. -/
  | raise (e : Exception)
  | interrupt (e : Accepted)
  /-- An access the hardware makes unasked. -/
  | speculative (e : MemEvent)
  /-- Bytes read earlier take the place of this access. -/
  | early (e : MemEvent)
  /-- A cached walk is dropped. -/
  | evict

def ProcessorEvent.ofTranslation : Option MemEvent → ProcessorEvent
  | some e => .memory e
  | none => .tau

def ProcessorEvent.access : ProcessorEvent → Option MemEvent
  | .memory e | .speculative e => some e
