




























          (Bits.ofNat 32 (current.toNat - k) == x) = false :=
          Bits.ofNat 32 (current.toNat - k) - 1#32 := by bv_omega
        (Reaches.step ⟨.timer (i := i) (which := .apic), rfl⟩ ?_)
        Apic.pulse, Countdown.step, Countdown.expires, Platform.post, get_set_self,
        beq_false_of_ne (by unfold Bits.toNat at *; bv_omega)
        set_set, more, next]
      (s.setCountdown i (.counting periodic initial (.ofNat 32 (current.toNat - k)))) := by
      erw [set_get]
      exact .start
      have : Bits.ofNat 32 (current.toNat - 0) = current := by simp
      have more (x : BitVec 32) (small : x.toNat ≤ 1) :
      have next : Bits.ofNat 32 (current.toNat - (k + 1)) =
      Option.some.injEq] at served
      refine Lts.Reachable.trans (ih (by omega))
      refine Lts.Reachable.trans ih (Reaches.step ⟨.tick (i := i), rfl⟩ ?_)
      simp [State.setCountdown, State.machine, Machine.timerStep, Apic.timerStep, Apic.timerSignal,
      simp only [State.machine, Platform.tick, set_set, get_set_self, Nat.add_assoc]
      simp only [State.setCountdown, this, ← now]
      { s with platform.time := s.platform.time.set i (s.platform.time.get i + k) } := by
    (h : Interp.serveMemory p m i k e = some m') : m'.contents = m.contents.write (updated e) := by
    (l, .of t (writtenBy s.mem a l))
    (s.setCountdown i (.counting periodic initial left)).pulse i
    all_goals cases served; rfl
    case memory | speculative => obtain ⟨_, h, rfl⟩ := served; exact serveMemory_contents h
    case platform => obtain ⟨_, _, rfl⟩ := served; rfl
    case receive => obtain ⟨_, rfl⟩ := provided_some.1 served; rfl
    cases e <;> simp only [Interp.serve, bind, pure, Option.bind_eq_some_iff,
    if current == 0#32 || pulses == 0 then s else
    induction k with
    induction k with
    let left := Bits.ofNat 32 (current.toNat - pulses + 1)
    obtain ⟨_, _, _, code, _, rfl, rfl⟩ := h
    obtain ⟨_, ⟨e, queued, _, rfl⟩, rfl, rfl⟩ := h
    obtain ⟨⟨e, _⟩, _, u, served, rfl, rfl⟩ := h
    obtain ⟨⟨⟩⟩ | _ := refetched_iff.2 ⟨_, code⟩ <;> rfl
    Option (Label n × State n Bytes) :=
    Option.bind_eq_some_iff, provided_some, Option.some.injEq, Prod.mk.injEq] at h
    rfl
    rw [writtenBy, queued]
    S.Reachable s u := .step .start (same ▸ h)
    t.mem.contents = s.mem.contents.write (writtenBy s.mem a l) := by
    x86 cfg s.machine l (s.install t).machine := by
    | succ k ih =>
    | succ k ih =>
    | zero =>
    | zero => rw [Nat.add_zero, set_get]; exact .start
  all_goals obtain ⟨rfl, rfl⟩ := h; rfl
  case device => obtain ⟨_, h, rfl, rfl⟩ := h; exact serveMemory_contents h
  case h_2 => exact .start
  case processor =>
  case propagate | repeatStore =>
  case shootdown =>
  case skipShootdown | splitShootdown => obtain ⟨_, _, _, rfl, rfl⟩ := h; rfl
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, bind, pure,
  cases serveMemory_iff.1 ⟨_, h⟩ <;> rfl
  cores : Table (Fin n) Processor
  dsimp only
  exact Lts.Reachable.trans this (Reaches.step ⟨.timer (i := i) (which := .apic), rfl⟩ rfl)
  exact step
  have := next_contents cfg legal
  have := silent (min pulses (BitVec.toNat current) - 1) (by bv_omega)
  have := ticks (time - s.platform.time.get i)
  have silent (k) (h : k < current.toNat) : s.Reaches cfg
  have step := (interpreterExact ..).2 ⟨a, legal⟩
  have ticks (k) : s.Reaches cfg
  let t := s.machine.timerStep i .apic
  let whole := s.machine
  match (s.cores.get i).apic.timer.countdown with
  match firstStep cfg whole (plan whole) with
  mem : Store n σ
  next => exact .start
  next found => exact .step .start (firstStep_sound cfg s found)
  obtain ⟨a, -, h⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨l, t⟩, legal, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  plan.findSome? fun a => (Interp.next x86Isa cfg s a).map fun (l, t) =>
  platform : Platform n
  prefetched : Table (Agent (Fin n)) (List Prefetched)
  queue : Table (Agent (Fin n)) (List BufferEntry)
  ram : σ
  rename_i periodic initial current now
  rename_i running
  rw [show _ - _ = BitVec.toNat current - pulses + 1 by bv_omega] at this
  rw [← this]
  rwa [Nat.add_comm, Nat.sub_add_eq_max] at this
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at running
  simp only [State.machine, State.of, State.install, Ram.write_eq] at this ⊢
  split
  split
  split
  unfold Bits.toNat at *
  unfold State.countDown
  unfold State.take
  { s with cores := s.cores.set i { s.cores.get i with apic.timer.countdown := x } }
  { s with cores := t.processors, platform := t.platform }
  { s with platform.time := s.platform.time.set i (max time (s.platform.time.get i)) }
  { t with mem.ram := Ram.write s.mem.ram t.mem.ram }
  | .counting periodic initial current =>
  | .device .. | .deviceInterrupt _ | .processor _ (.platform ..) => false
  | .propagate a k, _ | .repeatStore a k, _ => (m.buffer.get a)[k]?.elim [] (·.bytes)
  | .rmw _ changes | .walkUpdate changes => newBytes changes
  | _ => []
  | _ => s
  | _ => true
  | _, .device _ e => updated e.event
  | _, .processor _ e => e.access.elim [] updated
  | _, _ => []
  | none => (none, s)
  | some (l, t) => (some l, s.install t)
  · exact .start
  ⟨s.cores, ⟨Ram.contents s.mem.ram, s.mem.queue, s.mem.prefetched⟩, s.platform⟩
  ⟨s.processors, ⟨ram, s.mem.buffer, s.mem.prefetched⟩, s.platform⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A machine that keeps its memory contents in a `Ram`, and the steps a driver takes on it. -/
/-- `s` with `ram` in place of its contents. -/
/-- One step of the interpreter: the first legal action of the plan, if any. -/
/-- Pulse a counting timer `pulses` times, or until it expires. -/
/-- The bytes a step writes to memory. -/
/-- The first legal action's step, with the bytes written in place of the contents. The result
/-- The steps that involve no device and no request to the platform. -/
/-- Tick until the clock of processor `i` shows `time` or more. -/
@[inline] def State.install (t : State n Bytes) : State n σ :=
@[inline] def State.machine : X86Machine n :=
@[inline] def State.of (s : X86Machine n) (ram : σ) : State n σ :=
@[inline] def State.take (plan : X86Machine n → List (Action n)) : Option (Label n) × State n σ :=
@[noinline] def firstStep (s : X86Machine n) (plan : List (Action n)) :
@[specialize] def State.act (a : Action n) : State n σ := (s.take cfg fun _ => [a]).2
abbrev State.Reaches (s t : State n σ) : Prop := (system cfg).Reachable s.machine t.machine
abbrev system : Lts (Label n) (X86Machine n) := fun s l t => x86 cfg s l t ∧ internal l
def internal : Label n → Bool
def State.countDown (pulses : Nat) : State n σ :=
def State.tickTo (time : Nat) : State n σ :=
def updated : MemEvent → Bytes
def writtenBy (m : Memory (Fin n)) : Action n → Label n → Bytes
does not refer to the old contents, so that they can be overwritten. -/
end X86.Fast
export Table (get_set_self set_set set_get)
import X86.Proofs.Interp
import X86Run.Fast.Queue
namespace X86.Fast
private def State.pulse : State n σ :=
private def State.setCountdown (x : Countdown) : State n σ :=
structure State (n : Nat) (σ : Type) where
structure Store (n : Nat) (σ : Type) where
theorem countDown_reaches (pulses) : s.Reaches cfg (s.countDown i pulses) := by
theorem firstStep_sound {plan l t} (found : firstStep cfg s.machine plan = some (l, t)) :
theorem next_contents {isa s a l t} (h : Interp.next isa cfg s a = some (l, t)) :
theorem Reaches.step {σ : Type} {S : Lts (Label n) σ} {s l t u} (h : S s l t) (same : t = u) :
theorem serveMemory_contents {p i k e} {m m' : Memory (Fin n)}
theorem take_reaches (plan) : (x86 cfg).Reachable s.machine (s.take cfg plan).2.machine := by
theorem tickTo_reaches (time) : s.Reaches cfg (s.tickTo i time) := by
variable (cfg : Config n)
variable [Ram σ] (s : State n σ) (i : Fin n)
variable {n : Nat} {σ : Type}
