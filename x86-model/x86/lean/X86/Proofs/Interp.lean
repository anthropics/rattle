






















          ⟨.setDirty entry j k, by simp [stepProcessor, lookingUp, Lookup.linear?, guardThen, *]⟩
        by simp [next, provided_some, sent, retired, waited_iff.1 a, waited_iff.1 b, c]⟩
        by simp [serveMemory, serveFetch, provided_some, a, b, Bytes.loc, ← c, -List.map_take]⟩
        by simp_all [answer, lookUpForGuest, Lookup.linear?]⟩
        dsimp only at g
        dsimp only at g
        dsimp only at g
        dsimp only at g
        exact
        exact .answerEarly ‹_› a c
        exact .head ((interpreterExact ..).2 ⟨a, h⟩) (ih (step + 1) y.2)
        exact ⟨.guestSetDirty entry k, by simp [stepProcessor, lookingUp, guardThen, *]⟩
        exact ⟨.guestWalk entry k, by simp [stepProcessor, guardThen, g, hk]⟩
        exact ⟨.walk entry k, by simp [stepProcessor, guardThen, g, hk]⟩
        obtain ⟨a, _, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨entry, j, k, hk⟩ := Tlb.mark_iff.1 b
        obtain ⟨entry, k, hk⟩ := GuestTlb.fill_iff.1 a
        obtain ⟨entry, k, hk⟩ := Tlb.fill_iff.1 a
        obtain ⟨entry, k, rfl, hk⟩ := GuestTlb.mark_iff.1 b
        simp [serveMemory, serveFetch, provided_some, -List.any_eq_true, -List.any_flatMap, *]⟩
        true := by
        ⟨.skipShootdown before.length, by simp [next, provided_some, sent, a, b, waited_iff.1 c]⟩
        ⟨.splitShootdown before.length, by simp [next, provided_some, sent, a, b, waited_iff.1 c]⟩
      (by simp [List.take_eq_take_iff])
      cases a with
      cases a with
      cases b with
      cases e <;> cases x <;> exact ⟨k, by simp [serve, a]⟩
      dsimp only at g
      exact
      exact
      exact .evict (.host _ _ _ (split_at (List.getElem?_eq_getElem a)))
      exact .processor (stepCore_iff.2 ⟨_, a⟩) (serve_iff.2 ⟨_, b⟩)
      exact .propagate _ _ _ (split_at a) b
      exact .readAhead c ‹_› (ReadAhead.step_iff.2 ⟨_, b⟩)
      exact .receive _ _ (split_at (beq_iff_eq.1 a)) b
      exact .repeatStore _ _ _ (split_at a) b c d
      exact .shootdown _ _ (split_at x) a (waited_iff.2 b) (waited_iff.2 c) (refetched_iff.2 ⟨_, d⟩)
      exact .skipShootdown _ _ (split_at x) a b (waited_iff.2 c)
      exact .splitShootdown _ _ (split_at x) a b (waited_iff.2 c)
      exact ⟨.device d e, by simp [next, (serveMemory_device e).symm.trans a]⟩
      exact ⟨.execute .blank, by rw [stepProcessor, a]; rfl⟩
      exact ⟨.execute x, by simp [stepProcessor, Interp.execute, a, hx]⟩
      exact ⟨.interrupt x, by simp [stepProcessor, provided_some, a, hx]⟩
      exact ⟨.processor i x k, by simp [next, hx, hk]⟩
      exact ⟨.readAhead k, by simp [stepProcessor, translating, provided_some, a, b, hk]⟩
      exact ⟨.shootdown before.length keep,
      exact ⟨1, by
      exact ⟨newer.length + 2,
      exact ⟨o.length, .inr (by simpa [repeatStore, provided_some, a, c, d] using b)⟩
      exact ⟨{ Oracle.blank with entry := entry, lookup := k },
      exact ⟨{ Oracle.blank with entry := entry, lookup := k }, by simp [answer, g, hk]⟩
      GuestTlb.linear?_some] at h
      have ⟨a, b⟩ := Bool.and_eq_true_iff.1 a
      next => exact .start
      next y h =>
      obtain ⟨_, a, rfl⟩ := h; exact .memory rfl (serveMemory_iff.1 ⟨_, a⟩)
      obtain ⟨_, a, x, rfl, y, b, g, rfl, rfl⟩ := h
      obtain ⟨_, x, _, d, ⟨⟨a, b⟩, c⟩, rfl, rfl⟩ := h
      obtain ⟨_, x, ⟨⟨a, b⟩, c⟩, rfl, rfl⟩ := h
      obtain ⟨_, x, ⟨⟨a, b⟩, c⟩, rfl, rfl⟩ := h
      obtain ⟨a, rfl, rfl⟩ := h
      obtain ⟨a, rfl⟩ := provided_some.1 h
      obtain ⟨e, a, b, rfl⟩ := h
      obtain ⟨e, a, ⟨⟨b, c⟩, d⟩, rfl⟩ := h
      obtain ⟨entry, k, hk⟩ := GuestTlb.translate_iff.1 h
      obtain ⟨entry, k, hk⟩ := Tlb.translate_complete h
      obtain ⟨k, a⟩ := serveMemory_iff.2 a
      obtain ⟨k, a⟩ := serveMemory_iff.2 a
      obtain ⟨k, h | h⟩ := internal_iff.1 a
      obtain ⟨k, hk⟩ := ReadAhead.step_iff.1 d
      obtain ⟨k, hk⟩ := serve_iff.1 b
      obtain ⟨keep, c⟩ := refetched_iff.1 c
      obtain ⟨x, a, y, b, c, rfl, rfl⟩ := h
      obtain ⟨x, a, y, b, g, rfl, rfl⟩ := h
      obtain ⟨x, a, y, b, rfl, rfl⟩ := h
      obtain ⟨x, hx⟩ := accept_iff.1 b
      obtain ⟨x, hx⟩ := answer_complete b
      obtain ⟨x, hx⟩ := stepCore_iff.1 a
      obtain ⟨y, a, g, rfl, rfl⟩ := h; exact .walk (.guest (GuestTlb.fill_iff.2 ⟨_, _, a⟩) g)
      obtain ⟨y, a, u, b, rfl, rfl⟩ := h
      Option.some.injEq, Bool.not_eq_true'] at h
      Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, ltb_iff, Bool.not_eq_true',
      Prod.mk.injEq] at h
      simp only [provided_some, Bool.and_eq_true, Bool.not_eq_true', Prod.mk.injEq] at h
      simp only [provided_some, Bool.and_eq_true, Bool.not_eq_true', Prod.mk.injEq] at h
      simp only [provided_some, Bool.and_eq_true, Prod.mk.injEq] at h
      split at a
      split at a
      split at a <;> cases a
      split at b
      unfold answeredEarly at b
      unfold lookingUp at a
      unfold lookingUp at a
      unfold translating at a
      | (obtain ⟨rfl, rfl⟩ := h; constructor)
      | (subst h; constructor)
      | guest a g =>
      | guest b g =>
      | host a g =>
      | host b g =>
      | host before _ _ a => exact ⟨.evict before.length, by simp [stepProcessor, provided_some, a]⟩
      | linear k h => exact ⟨.evictLinear k, provided_some.2 ⟨ltb_iff.2 h, rfl⟩⟩
      | nested k h => exact ⟨.evictNested k, provided_some.2 ⟨ltb_iff.2 h, rfl⟩⟩
      · cases a
      · cases a
      · cases b
      · exact .setDirty ‹_› (.guest (GuestTlb.mark_iff.2 ⟨_, _, rfl, b⟩) g) a
      · exact .setDirty ‹_› (.host (Tlb.mark_iff.2 ⟨_, _, _, b⟩) g) a
      · exact ⟨.propagate i k, by simp [next, h]⟩
      · exact ⟨.repeatStore i k, by simp [next, h]⟩
      · obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.1 b
      ∃ b, shootdownPrefetch cfg s i b = some m := by
    (h : Interp.execute isa p cpu ram c x c.status = some (e, c')) :
    (h : serveFetch p m i loc b k = some m') :
    (machine isa cfg).EndsIn s t t.outcome := by
    (∃ k, serveMemory p m i k e = some m') ↔ m.Serve p i e m' := by
    all_goals exact h ▸ .alone rfl
    all_goals first
    case answerEarly =>
    case device => obtain ⟨_, a, rfl, rfl⟩ := h; exact .device (serveMemory_iff.1 ⟨_, a⟩)
    case deviceInterrupt => obtain ⟨rfl, rfl⟩ := h; exact .deviceInterrupt
    case evict =>
    case evictLinear => obtain ⟨a, rfl, rfl⟩ := h; exact .evict (.linear _ a)
    case evictNested => obtain ⟨a, rfl, rfl⟩ := h; exact .evict (.nested _ a)
    case execute => exact execute_sound h
    case guestSetDirty =>
    case guestWalk =>
    case interrupt => obtain ⟨y, a, b, rfl, rfl⟩ := h; exact .interrupt b (accept_iff.2 ⟨_, a⟩)
    case lease => obtain ⟨_, a, rfl, rfl⟩ := h; exact .lease a
    case lose => obtain ⟨⟨a, b⟩, rfl, rfl⟩ := h; exact .lose a (by simp [b])
    case memory | speculative =>
    case platform => obtain ⟨_, a, rfl⟩ := h; exact .platform (servePlatform_iff.2 a)
    case prefetch => obtain ⟨⟨a, b⟩, rfl, rfl⟩ := h; exact .prefetch a b
    case processor =>
    case propagate => obtain ⟨_, a, rfl, rfl⟩ := h; exact .memory (internal_iff.2 ⟨_, .inl a⟩)
    case readAhead =>
    case receive =>
    case receive => obtain ⟨rfl, rfl⟩ := h; exact .receive
    case repeatStore => obtain ⟨_, a, rfl, rfl⟩ := h; exact .memory (internal_iff.2 ⟨_, .inr a⟩)
    case setDirty =>
    case shootdown =>
    case skipShootdown =>
    case splitShootdown =>
    case tick => obtain ⟨rfl, rfl⟩ := h; exact .tick
    case timer => obtain ⟨rfl, rfl⟩ := h; exact .timer
    case walk => obtain ⟨y, a, g, rfl, rfl⟩ := h; exact .walk (.host (Tlb.fill_iff.2 ⟨_, _, a⟩) g)
    cases a <;> simp only [next, bind, pure, Option.bind_eq_some_iff, Option.some.injEq,
    cases a <;> simp only [stepProcessor, bind, Option.bind_eq_some_iff, provided_some,
    cases e <;> simp only [serve, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    cases h <;> simp [servePlatform, provided_some]
    cases h with
    cases h with
    cases h with
    cases h with
    cases h with
    cases h with
    cases h with | guest h =>
    cases q <;> simp only [servePlatform, provided_some, beq_iff_eq, Option.some.injEq] at h
    exact .answer s (answer_sound b)
    exact .translatePhysical (.guest (GuestTlb.translate_iff.2 ⟨_, _, b⟩) (Bool.or_true _))
    exact ⟨{ Oracle.blank with entry := entry, lookup := k }, by simp [answer, lookUpForGuest, hk]⟩
    have := Memory.Serve.fetchEarly (p := p) _ x _ (x.bytes.take loc.length) (split_at a) c
    l = l.take k ++ a :: l.drop (k + 1) := by
    let t := run isa cfg schedule step fuel s
    m.Internal p i m' ↔ ∃ k, propagate p m i k = some m' ∨ repeatStore p m i k = some m' := by
    m.Serve p i (.fetch loc b) m' := by
    Machine.Serve cfg (x86Memory cfg.profile) s i e t ↔ ∃ k, serve cfg s i k e = some t := by
    Machine.ShootdownOrdered cfg (x86Memory cfg.profile) s x i ↔ shootdownOrdered cfg s x i =
    Machine.ShootdownPrefetch cfg (x86Memory cfg.profile) s.mem i m ↔
    obtain ⟨entry, k, hk⟩ := GuestTlb.translate_iff.1 h
    obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    Option.bind_eq_some_iff, Bool.not_eq_true'] at h
    Platform.Serve cfg s i q a s' ↔ servePlatform cfg s i q a = some s' := by
    Processor.Answer p cpu ram c q a e c' := by
    Processor.Step isa p cpu ram c e c' := by
    Processor.Step isa p cpu ram c e c' ↔ ∃ a, stepProcessor isa p cpu ram c a = some (e, c') := by
    rw [answer] at h
    rwa [← d] at this
    serveMemory p m i k e.event = serveMemory p m i 0 e.event := by
    split
    split at h <;> obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> try simp only [provided_some, Bool.and_eq_true, Bool.or_eq_true,
    unfold Interp.run
    unfold serveMemory at h
    | @device d e _ a =>
    | @lease e _ a => exact ⟨.lease e, by simp [stepProcessor, a]⟩
    | @lose page a b => exact ⟨.lose page, by simp only [stepProcessor, a, b]; rfl⟩
    | @memory i _ a =>
    | @processor i _ _ _ a b =>
    | _ => exact ⟨0, by simp [serveMemory, serveFetch, provided_some, *]⟩
    | alone a => cases e <;> cases a <;> exact ⟨0, rfl⟩
    | answer a b =>
    | answerEarly a b c => exact ⟨.answerEarly, by simp [stepProcessor, answeredEarly, a, b, c]⟩
    | deviceInterrupt => exact ⟨.deviceInterrupt _, rfl⟩
    | evict a =>
    | fetchEarly newer _ _ _ a b c =>
    | fetchKeeping | fetchPatched | fetchRewritten | fetchUnsettled =>
    | guest h g =>
    | host h g =>
    | interrupt a b =>
    | memory x a =>
    | platform a => exact ⟨0, by simp [serve, servePlatform_iff.1 a]⟩
    | prefetch a b => exact ⟨.prefetch _, provided_some.2 ⟨Bool.and_eq_true_iff.2 ⟨a, b⟩, rfl⟩⟩
    | propagate o _ _ a b => exact ⟨o.length, .inl (by simpa [propagate, provided_some, a] using b)⟩
    | readAhead a b d =>
    | receive => exact ⟨.receive _, rfl⟩
    | receive before _ a b => exact ⟨before.length, by simp [serve, provided_some, a, b]⟩
    | repeatStore o _ _ a b c d =>
    | setDirty a b x =>
    | shootdown before _ sent retired a b c =>
    | skipShootdown before _ sent a b c =>
    | splitShootdown before _ sent a b c =>
    | start a | commit a | stop a | resume a | wake a | raise a =>
    | tick => exact ⟨.tick _, rfl⟩
    | timer => exact ⟨.timer _ _, rfl⟩
    | walk a =>
    · cases h; exact .dropped .discardPrefetch
    · exact .fetchKeeping _ a
    · exact .fetchPatched _ a c
    · exact .fetchRewritten _ a c
    · exact .fetchUnsettled _ a (Bool.or_eq_true_iff.2 c)
    · exact .start
    · exact .translate (.guest (GuestTlb.translate_iff.2 ⟨_, _, b⟩) (by simp [*]))
    · exact .translate (.host (Tlb.translate_sound b) (by simp_all))
    · exact h ▸ .buffered _
    · exact h ▸ .discardPrefetch
    · exact h ▸ .discardRewritten
    · exact h ▸ .prefetch _
    · exact h ▸ .store ..
    · exact h.2 ▸ .drain h.1
    · exact h.2 ▸ .lfence h.1
    · exact h.2 ▸ .load _ h.1.1 h.1.2
    · exact h.2 ▸ .rmw _ _ h.1.1 h.1.2
    · exact h.2 ▸ .walkUpdate _ h.1.1 h.1.2
    · exact h.2 ▸ h.1.elim (.walkRead _) fun a => .walkReadPastBuffer _ a.1 a.2
    · exact serveFetch_sound h
    · exact ⟨false, rfl⟩
    · exact ⟨true, provided_some.2 ⟨a, rfl⟩⟩
    · obtain ⟨a, rfl⟩ := provided_some.1 h; exact .kept a
    · simp only [propagate, bind, Option.bind_eq_some_iff, provided_some] at h
    · simp only [repeatStore, bind, Option.bind_eq_some_iff, provided_some, Bool.and_eq_true] at h
    · split
    ∃ x, answer p cpu ram c x q = some (a, e, c') := by
  cases h with
  cases h with
  cases q with
  cases q with
  constructor
  constructor
  constructor
  constructor
  constructor
  constructor
  constructor
  induction fuel generalizing step s with
  intro n isa cfg s t l
  next => cases h
  next s =>
  next s => cases h; exact .commit s
  next s => cases h; exact .raise s
  next s => cases h; exact .resume s
  next s => cases h; exact .start s
  next s => cases h; exact .stop s
  next s => cases h; exact .wake s
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rcases e with _ | _ | _ | f <;> first | rfl | (cases f <;> rfl)
  refine ⟨?_, rfl⟩
  refine ⟨fun h => ?_, (·.elim (fun a => .drained (.drain a)) .skipped)⟩
  rw [shootdownOrdered, Bool.or_eq_true]
  simp
  simp [value]
  split at h
  split at h <;> simp only [provided_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bind,
  unfold Interp.execute at h
  unfold serveFetch at h
  | @platform _ a => obtain ⟨x, rfl⟩ := platformAnswer_onto a; exact ⟨x, rfl⟩
  | _ => cases h; constructor
  | _ => exact ⟨.blank, rfl⟩
  | _ => exact ⟨.blank, rfl⟩
  | any => obtain ⟨b, ⟨⟩⟩ := provided_some.1 h; exact .any (leb_iff.1 b)
  | any b => exact ⟨{ Oracle.blank with number := _ }, provided_some.2 ⟨leb_iff.2 b, rfl⟩⟩
  | choice => obtain ⟨b, ⟨⟩⟩ := provided_some.1 h; exact .choice b
  | choice b => exact ⟨{ Oracle.blank with flag := _ }, provided_some.2 ⟨b, rfl⟩⟩
  | clock => exact ⟨{ Oracle.blank with number := _ }, rfl⟩
  | drained a => exact (serveMemory_iff.2 a).elim fun _ a => .inl (provided_some.1 a).1
  | fetch => exact ⟨{ Oracle.blank with code := _ }, rfl⟩
  | load | rmw => exact ⟨.value _, by rw [answer, Oracle.ofNat_value]⟩
  | portIn => exact ⟨.value a, Oracle.ofNat_value a⟩
  | readMsr | random => exact ⟨{ Oracle.blank with register := _ }, rfl⟩
  | skipped a => exact .inr a
  | succ fuel ih =>
  | tlbsync => exact ⟨{ Oracle.blank with flag := _ }, rfl⟩
  | translate =>
  | translate h =>
  | translatePhysical =>
  | translatePhysical h =>
  | zero => exact .start
  · intro h
  · intro h
  · intro h
  · intro h
  · intro h
  · intro h
  · intro h
  · intro ⟨k, h⟩
  · obtain ⟨(⟨a, rfl | ⟨rfl, c⟩⟩ | ⟨⟨rfl, a⟩, c⟩) | ⟨⟨rfl, a⟩, c⟩, rfl⟩ := h
  · obtain ⟨rfl, rfl⟩ := h; exact .fetch _
  · obtain ⟨x, a, ⟨⟨c, d⟩, rfl⟩, rfl⟩ := h
  · rintro (⟨⟨⟩⟩ | a)
  · rintro ⟨_ | _, h⟩
  · rintro ⟨a, h⟩
  · rintro ⟨a, h⟩
  · rintro ⟨k, h | h⟩
  · rintro ⟨k, h⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `InterpreterExact`: each function of the interpreter against its relation. -/
/-- The machine can reach the state where the interpreter stops, whatever its outcome. -/
@[expose] public section
def Oracle.blank : Oracle := ⟨0, false, none, none, 0#64, .noWalk⟩
def Oracle.value {w : Nat} (v : Bits w) : Oracle := { blank with number := v.toNat }
end X86
module
namespace X86
open Interp
public import X86.Exec.Run
public import X86.Proofs.GuestPaging
public import X86.Proofs.Reachable
public import X86.Theory.Theorems
theorem answer_complete {cpu ram c q a e c'} (h : Processor.Answer p cpu ram c q a e c') :
theorem answer_sound {cpu ram c x q a e c'} (h : answer p cpu ram c x q = some (a, e, c')) :
theorem execute_sound {isa cpu ram c x e c'}
theorem internal_iff {π : Type} [DecidableEq π] {m m' : Memory π} {i} :
theorem Interp.run_endsIn {n} (isa) (cfg : Config n) (schedule step fuel s) :
theorem interpreterExact : Theorems.InterpreterExact := by
theorem Oracle.ofNat_value {w : Nat} (v : Bits w) : Bits.ofNat w (value v).number = v := by
theorem platformAnswer_onto {q : PlatformReq} (a : q.Ans) : ∃ x, platformAnswer x q = a := by
theorem refetched_iff {cfg : Config n} {s i m} :
theorem serve_iff {cfg : Config n} {s t i e} :
theorem serveFetch_sound {π : Type} [DecidableEq π] {m m' : Memory π} {i loc b k}
theorem serveMemory_device {π : Type} [DecidableEq π] {m : Memory π} {i k} (e : DeviceAccess) :
theorem serveMemory_iff {π : Type} [DecidableEq π] {m m' : Memory π} {i e} :
theorem servePlatform_iff {cfg : Config n} {s s' i q a} :
theorem split_at {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
theorem stepCore_iff {isa cpu ram c e c'} :
theorem waited_iff {cfg : Config n} {s x i} :
variable {n : Nat} {p : Profile}
