-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Reachable
import X86User.Linux.Interface
import X86User.Proofs.Interp
import X86Run.Run.Engine.Live
import X86Run.Run.Engine.Ram

/-! A process whose memory is a `Ram`, and single steps on it. -/
namespace X86.User
open Linux
variable {c : Nat} {κ σ : Type}

/-- The request whose reply the thread waits for. -/
def Thread.awaited : Thread interface κ → Option Request
  | .inKernel _ (.ask (.receive q _ _) _) => some q
  | _ => none

namespace Runner

export Table (get_set_self set_set set_get)

/-- A process with `ram` in place of the contents of its memory, and its last event. -/
structure Split (κ σ : Type) where
  ram : σ
  threads : Live interface κ
  kernel : κ
  queue : Table (Agent Nat) (List BufferEntry)
  /-- Code fetched early, by thread. -/
  copies : Array (List Prefetched)
  lastEvent : Option (Event interface)
  status : Option ExitStatus

abbrev RunState (κ : Type) := Split κ Ram

def copiesOf (held : Array (List Prefetched)) : Table (Agent Nat) (List Prefetched) :=
  .ofFn fun
    | .processor i => held.getD i []
    | .device _ => []

def Split.mem (s : RunState κ) : Memory Nat := ⟨s.ram.contents, s.queue, copiesOf s.copies⟩

def Split.with (s : RunState κ) (threads : Threads interface κ) : UserMachine interface κ :=
  ⟨threads, s.kernel, s.mem, s.status⟩

/-- Slow after many threads have ended. -/
def Split.machine (s : RunState κ) : UserMachine interface κ := s.with s.threads.expand

/-- Only the threads that hold pins, without their numbers. -/
def Split.dense (s : RunState κ) : UserMachine interface κ := s.with s.threads.pinning

def Split.set (s : RunState κ) (i : Nat) (t : Thread interface κ) : RunState κ :=
  { s with threads := s.threads.set i t }

/-- The state of the kernel as thread `i` sees it. -/
def Split.seen (s : RunState κ) (K : Kernel interface κ) (i : Nat) : κ :=
  K.viewOf i s.kernel

/-- Thread `i` has no buffered store and no early copy of code. -/
def Split.clean (s : RunState κ) (i : Nat) : Bool :=
  (s.queue.get (.processor i)).isEmpty && (s.copies.getD i []).isEmpty

variable (h : UserConfig) (K : Kernel interface κ)

def Steps (s t : RunState κ) : Prop :=
  Lts.Reachable (Step x86Isa h K) s.machine t.machine

variable {h K} {s t u : RunState κ} {i : Nat}

theorem Split.get_machine : s.machine.threads.get i = s.threads.get i := s.threads.get_expand i

theorem Split.set_machine {x} : (s.set i x).machine = s.machine.setThread i x := by
  simp only [machine, set, Live.expand_set]; rfl

theorem Split.pinned_machine : s.machine.pinnedForWrite = s.dense.pinnedForWrite :=
  s.threads.pinned_expand

theorem Steps.refl : Steps h K s s := .start

theorem Steps.trans : Steps h K s t → Steps h K t u → Steps h K s u := Lts.Reachable.trans

/-- The buffered entry at position `k` leaves, if it may. -/
def Split.dequeue (s : RunState κ) (p : Profile) (i : Nat) (k : Nat) : RunState κ :=
  let a := Agent.processor i
  let q := s.queue.get a
  match q[k]? with
  | some e =>
    if (q.take k).all (e.passes p) then
      { s with ram := s.ram.write e.bytes, queue := s.queue.set a (q.take k ++ q.drop (k + 1)) }
    else s
  | none => s

theorem Steps.dequeue {k} : Steps h K s (s.dequeue h.cfg.profile i k) := by
  unfold Split.dequeue
  dsimp only
  split
  next found =>
    split
    next ready =>
      refine .head (l := (.background, none)) ?_ .start
      simpa [Split.machine, Split.with, Split.mem, Agent.isProcessor, Memory.land, Memory.overwrite,
        Memory.setBuffer, Ram.contents_write]
        using Step.memory (s := s.machine) (.propagate _ _ _ (split_at found) ready)
    next => exact .refl
  next => exact .refl

def updatedBy (old : Contents) : Req → Bytes
  | .rmw _ loc f => loc.place (f (old.read _ loc))
  | _ => []

/-- The bytes a step writes to memory. -/
def updated (K : Kernel interface κ) (s : UserMachine interface κ)
    (a : UserMachineAction c interface κ) (thread := s.threads.get) : Bytes :=
  match a with
  | .execute i _ =>
    match thread i with
    | .running _ _ (.ask q _) => updatedBy s.mem.contents q
    | _ => []
  | .kernel i x =>
    match thread i with
    | .inKernel _ (.ask (.rmw a f) _) =>
      ((s.seenBy K i).loc K (.word32 a .write)).place
        (f (Bits.ofNat 32 x.number, (s.seenBy K i).kernel)).1
    | _ => []
  | .propagate a k | .repeatStore a k => (s.mem.buffer.get (.processor a))[k]?.elim [] (·.bytes)
  | .act a _ _ => (K.effectOf s.kernel a).writes
  | _ => []

/-- The step fills whole frames, which the runner leaves to a new start. -/
def fills (K : Kernel interface κ) (s : UserMachine interface κ)
    (a : UserMachineAction c interface κ) (thread := s.threads.get) : Bool :=
  match a with
  | .exec .. => true
  | .kernel i _ =>
    match thread i with
    | .inKernel _ (.ask (.fork b) _) => b.inModel && b.copied (s.seenBy K i).kernel != 0
    | .inKernel _ (.ask (.exec ..) _) => true
    | _ => false
  | _ => false

theorem answer_contents {s : UserMachine interface κ} {r x q y}
    (e : Interp.answer h K s i r x q = some y) :
    y.2.2.contents = s.mem.contents.write (updatedBy s.mem.contents q) := by
  cases q <;> simp only [Interp.answer, bind, pure, Option.bind_eq_some_iff, provided_some] at e
  case any | choice => obtain ⟨_, rfl⟩ := e; rfl
  case translate | persist | changeTlb => cases e; rfl
  case readApic | writeApic | translatePhysical | virt => cases e
  case platform => obtain ⟨_, _, ⟨⟩⟩ := e; rfl
  case fetch =>
    obtain ⟨_, served, ⟨⟩⟩ := e
    obtain ⟨_, -, rfl⟩ := (serveFetch_sound served).fetch_kept
    rfl
  case rmw =>
    obtain ⟨_, served, -, rfl⟩ := e
    cases serve_sound served
    exact congrArg _ (Loc.newBytes_change ..)
  all_goals obtain ⟨_, served, ⟨⟩⟩ := e; cases serve_sound served <;> rfl

theorem enqueueAll_contents {m : Memory Nat} {a pieces} :
    (enqueueAll m a pieces).contents = m.contents := by
  induction pieces generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem next_contents {s t : UserMachine interface κ} {a l}
    (e : Interp.next x86Isa h K s a = some (l, t))
    (small : fills K s a = false) : t.mem.contents = s.mem.contents.write (updated K s a) := by
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, updated, bind, pure,
    Option.bind_eq_some_iff, provided_some] at e ⊢
  case propagate | repeatStore => obtain ⟨_, ⟨_, queued, _, rfl⟩, ⟨⟩⟩ := e; rw [queued]; rfl
  case act => obtain ⟨_, _, _, ⟨⟩⟩ := e; rfl
  case contest => cases e.2; rfl
  case reread => obtain ⟨_, _, ⟨⟩⟩ := e; rfl
  case exec => cases small
  case signal =>
    split at e <;> try contradiction
    obtain ⟨_, ⟨⟩⟩ := provided_some.1 e
    rfl
  case prefetch => obtain ⟨_, _, _, ⟨⟩⟩ := e; rfl
  case forget | stutter => cases e; rfl
  case execute =>
    split at e <;> try contradiction
    rename_i now
    rw [now]
    unfold Interp.execute at e
    split at e <;> try (cases e <;> rfl)
    obtain ⟨_, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    exact (answer_contents answered :)
  case loadUnknown =>
    split at e <;> try contradiction
    obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    cases serve_sound served
    rfl
  case kernel =>
    split at e <;> try contradiction
    obtain ⟨⟨_, _⟩, worked, e⟩ := Option.bind_eq_some_iff.1 e
    cases (provided_some.1 e).2
    simp only [fills, ‹s.threads.get _ = _›] at small ⊢
    split
    next same =>
      cases same
      simp only [Interp.kernelStep] at worked
      split at worked <;> try contradiction
      obtain ⟨_, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 worked
      obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 answered
      cases serve_sound served
      exact congrArg _ (Loc.newBytes_change ..)
    next other =>
      cases work_sound worked <;> try rfl
      case copyOut => exact enqueueAll_contents
      cases ‹KernelAnswer ..›
      case rmw => exact absurd rfl (other _ _ _ _)
      case store => cases ‹UserMachine.Serves ..›; rfl
      case exec => cases small
      case fork =>
        simp only [‹ForkChild.inModel _ = true›, Bool.true_and, bne_eq_false_iff_eq] at small
        refine Table.ext _ _ fun a => ?_
        simp [UserMachine.afterFork, UserMachine.setThread, fillFrames, Memory.setPrefetched, small]
        rfl
      all_goals rfl
  all_goals split at e <;> cases e; rfl

/-! ## Copies of code -/

def Bare (a : Agent Nat) (t : Table (Agent Nat) (List Prefetched)) : Prop := t.get a = []

section
variable {b : Agent Nat} {m m' : Memory Nat} (bare : Bare b m.prefetched)
  (other : b ≠ .processor i)
include bare

theorem Bare.land (noticed bytes) : Bare b (m.land noticed bytes).prefetched := by
  rw [Bare, Memory.land_prefetched, bare]; rfl

theorem Bare.enqueueAll {a pieces} : Bare b (User.enqueueAll m a pieces).prefetched := by
  induction pieces generalizing m with
  | nil => exact bare
  | cons _ _ ih => exact ih (bare.land false _)

include other

theorem Bare.set (l) : Bare b (m.setPrefetched (.processor i) l).prefetched :=
