-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Interp
import X86Run.Fast.Queue

/-! A machine that keeps its memory contents in a `Ram`, and the steps a driver takes on it. -/
namespace X86.Fast
variable {n : Nat} {σ : Type}

theorem Reaches.step {σ : Type} {S : Lts (Label n) σ} {s l t u} (h : S s l t) (same : t = u) :
    S.Reachable s u := .step .start (same ▸ h)

export Table (get_set_self set_set set_get)

structure Store (n : Nat) (σ : Type) where
  ram : σ
  queue : Table (Agent (Fin n)) (List BufferEntry)
  prefetched : Table (Agent (Fin n)) (List Prefetched)

structure State (n : Nat) (σ : Type) where
  cores : Table (Fin n) Processor
  mem : Store n σ
  platform : Platform n

/-- `s` with `ram` in place of its contents. -/
@[inline] def State.of (s : X86Machine n) (ram : σ) : State n σ :=
  ⟨s.processors, ⟨ram, s.mem.buffer, s.mem.prefetched⟩, s.platform⟩

def updated : MemEvent → Bytes
  | .rmw _ changes | .walkUpdate changes => newBytes changes
  | _ => []

/-- The bytes a step writes to memory. -/
def writtenBy (m : Memory (Fin n)) : Action n → Label n → Bytes
  | .propagate a k, _ | .repeatStore a k, _ => (m.buffer.get a)[k]?.elim [] (·.bytes)
  | _, .processor _ e => e.access.elim [] updated
  | _, .device _ e => updated e.event
  | _, _ => []

variable (cfg : Config n)

def internal : Label n → Bool
  | .device .. | .deviceInterrupt _ | .processor _ (.platform ..) => false
  | _ => true

/-- The steps that involve no device and no request to the platform. -/
abbrev system : Lts (Label n) (X86Machine n) := fun s l t => x86 cfg s l t ∧ internal l

/-- The first legal action's step, with the bytes written in place of the contents. The result
does not refer to the old contents, so that they can be overwritten. -/
@[noinline] def firstStep (s : X86Machine n) (plan : List (Action n)) :
    Option (Label n × State n Bytes) :=
  plan.findSome? fun a => (Interp.next x86Isa cfg s a).map fun (l, t) =>
    (l, .of t (writtenBy s.mem a l))

theorem serveMemory_contents {p i k e} {m m' : Memory (Fin n)}
    (h : Interp.serveMemory p m i k e = some m') : m'.contents = m.contents.write (updated e) := by
  cases serveMemory_iff.1 ⟨_, h⟩ <;> rfl

theorem next_contents {isa s a l t} (h : Interp.next isa cfg s a = some (l, t)) :
    t.mem.contents = s.mem.contents.write (writtenBy s.mem a l) := by
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, bind, pure,
    Option.bind_eq_some_iff, provided_some, Option.some.injEq, Prod.mk.injEq] at h
  case processor =>
    obtain ⟨⟨e, _⟩, _, u, served, rfl, rfl⟩ := h
    cases e <;> simp only [Interp.serve, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at served
    case memory | speculative => obtain ⟨_, h, rfl⟩ := served; exact serveMemory_contents h
    case platform => obtain ⟨_, _, rfl⟩ := served; rfl
    case receive => obtain ⟨_, rfl⟩ := provided_some.1 served; rfl
    all_goals cases served; rfl
  case propagate | repeatStore =>
    obtain ⟨_, ⟨e, queued, _, rfl⟩, rfl, rfl⟩ := h
    rw [writtenBy, queued]
    rfl
  case device => obtain ⟨_, h, rfl, rfl⟩ := h; exact serveMemory_contents h
  case shootdown =>
    obtain ⟨_, _, _, code, _, rfl, rfl⟩ := h
    obtain ⟨⟨⟩⟩ | _ := refetched_iff.2 ⟨_, code⟩ <;> rfl
  case skipShootdown | splitShootdown => obtain ⟨_, _, _, rfl, rfl⟩ := h; rfl
  all_goals obtain ⟨rfl, rfl⟩ := h; rfl

variable [Ram σ] (s : State n σ) (i : Fin n)

@[inline] def State.machine : X86Machine n :=
  ⟨s.cores, ⟨Ram.contents s.mem.ram, s.mem.queue, s.mem.prefetched⟩, s.platform⟩

abbrev State.Reaches (s t : State n σ) : Prop := (system cfg).Reachable s.machine t.machine

@[inline] def State.install (t : State n Bytes) : State n σ :=
  { t with mem.ram := Ram.write s.mem.ram t.mem.ram }

