






















      (M := x86Memory cfg.profile) (a := .processor i)
      (Memory.Internal.propagate [] e.entry (entries rest) (View.queue_eq.trans (h ▸ rfl)) rfl)
      Memory.setBuffer, set_set, ← Ram.write_eq] at this
      { v.machine s i with mem := w.memory s i })
    (inside : internal (.processor i e) = true) : Next s i v w := by
    (result : w.memory s i = m := by rfl) : Next s i v w :=
    (same : w.memory s i = v.memory s i := by rfl) : Next s i v w :=
    (served : (v.memory s i).Serve cfg.profile (.processor i) x m)
    (served : Machine.Serve cfg (x86Memory cfg.profile) (v.machine s i) i e
    exact .evict (.host kept (more ++ rest) x rfl)
    exact .step .start ⟨this, rfl⟩
    have := Machine.Step.memory (isa := x86Isa) (cfg := cfg) (s := v.machine s i)
    Next s i { v with status := .running x t } { v with status := .running x t' } := by
    Next s i { v with tlb := kept ++ dropped ++ rest } { v with tlb := kept ++ rest } := by
    refine .trans (.alone ?_ (e := .evict) rfl) ih
    rw [List.append_assoc, List.append_assoc]
    s.mem.prefetched.set (.processor i) v.copies⟩
    simp only [View.machine, View.memory, Agent.isProcessor, Memory.land_true, Memory.overwrite,
  .core step (.memory access (result ▸ served)) (by cases e <;> first | rfl | cases access)
  .core step (same ▸ .alone isLocal) (by cases e <;> first | rfl | cases isLocal)
  /-- A choice was just offered, so the next choice may size a batch. -/
  /-- The next step needs the interpreter. -/
  apic : Apic
  apx : Bool
  blocked : Bool
  bytes : List Byte
  copies : List Prefetched
  core : Fin n
  counted : length = bytes.length
  exact .step .start ⟨this, inside⟩
  fed : decodeBytes ⟨cfg.cpu core, mode, apx, false⟩ bytes = some instr
  get_set_self ..
  guest : GuestTlb
  have := Machine.Step.processor (s := v.machine s i) step served
  induction dropped with
  induction h with
  instr : Instr
  length : Nat
  match v.queue with
  memo : Memo cfg
  mode : Mode
  next e rest h =>
  Processor.Step x86Isa cfg.profile (cfg.cpu i) cfg.isRam
  queue : List Slot
  ram : σ
  regs : Regs
  retired : UInt64
  rw [← get_set_self s.processors i v.core] at step
  simp only [View.machine, set_set] at this
  small : Bool
  split
  status : Status
  tlb : Tlb
  unfold View.dequeue
  | [] => { v with blocked := true }
  | ask x _ ih => exact (x ..).trans ih
  | cons x more ih =>
  | e :: rest => { v with queue := rest, ram := Ram.write v.ram e.entry.bytes }
  | nil => rw [List.append_nil]; exact .refl
  | refl => exact .refl
  · exact .refl
  ∀ x k, Next s i { v with status := .running x (.ask q k) } { v with status := .running x (k a) }
  ⟨Ram.contents v.ram, s.mem.buffer.set (.processor i) (entries v.queue),
  ⟨s.processors.set i v.core, v.memory s i, s.platform⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The parts of a machine that one processor uses, laid out flat, and the steps they take. -/
/-- The machine `s` with processor `i` and memory taken from the view. -/
/-- The machine gives this answer and changes nothing else. -/
/-- The oldest buffered entry leaves. -/
@[inline] def View.dequeue (v : View cfg σ) : View cfg σ :=
@[inline] def View.machine (v : View cfg σ) : X86Machine n :=
@[inline] def View.memory (v : View cfg σ) : Memory (Fin n) :=
abbrev CoreStep (cfg : Config n) (i : Fin n) :=
abbrev Memo (cfg : Config n) := Array (Option (Decoded cfg))
def Next (v w : View cfg σ) : Prop := (system cfg).Reachable (v.machine s i) (w.machine s i)
def Quiet (s : X86Machine n) (i : Fin n) (v : View cfg σ) (q : Req) (a : q.Ans) : Prop :=
def View.core (v : View cfg σ) : Processor := ⟨⟨v.tlb, v.guest⟩, v.regs, v.status, v.apic, none⟩
end X86.Fast
import X86Run.Fast.Fetch
import X86Run.Fast.State
namespace X86.Fast
structure Decoded (cfg : Config n) where
structure View (cfg : Config n) (σ : Type) where
theorem Leads.next {x t t'} (h : Leads (Quiet s i v) t t') :
theorem Next.access {e x m} (step : CoreStep cfg i v.core e w.core) (access : e.access = some x)
theorem Next.alone {e} (step : CoreStep cfg i v.core e w.core) (isLocal : e.isLocal = true)
theorem Next.core {e} (step : CoreStep cfg i v.core e w.core)
theorem Next.dequeue : Next s i v v.dequeue := by
theorem Next.evict (kept dropped rest : Tlb) :
theorem Next.refl : Next s i v v := .start
theorem Next.trans (h : Next s i u v) (k : Next s i v w) : Next s i u w := Lts.Reachable.trans h k
theorem View.queue_eq : (v.memory s i).buffer.get (.processor i) = entries v.queue :=
variable {cfg : Config n} {σ : Type} [Ram σ] (s : X86Machine n) (i : Fin n)
variable {n : Nat}
variable {s i} {u v w : View cfg σ}
