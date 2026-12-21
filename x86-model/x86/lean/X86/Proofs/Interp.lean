-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.Run
public import X86.Theory.Theorems
public import X86.Proofs.Reachable
public import X86.Proofs.GuestPaging

/-! `InterpreterExact`: each function of the interpreter against its relation. -/

@[expose] public section
namespace X86
open Interp
variable {n : Nat} {p : Profile}

theorem split_at {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    l = l.take k ++ a :: l.drop (k + 1) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp

theorem serveFetch_sound {π : Type} [DecidableEq π] {m m' : Memory π} {i loc b k}
    (h : serveFetch p m i loc b k = some m') :
    m.Serve p i (.fetch loc b) m' := by
  unfold serveFetch at h
  split at h <;> simp only [provided_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bind,
    Option.bind_eq_some_iff, Bool.not_eq_true'] at h
  · obtain ⟨rfl, rfl⟩ := h; exact .fetch _
  · obtain ⟨(⟨a, rfl | ⟨rfl, c⟩⟩ | ⟨⟨rfl, a⟩, c⟩) | ⟨⟨rfl, a⟩, c⟩, rfl⟩ := h
    · exact .fetchKeeping _ a
    · exact .fetchPatched _ a c
    · exact .fetchRewritten _ a c
    · exact .fetchUnsettled _ a (Bool.or_eq_true_iff.2 c)
  · obtain ⟨x, a, ⟨⟨c, d⟩, rfl⟩, rfl⟩ := h
    have := Memory.Serve.fetchEarly (p := p) _ x _ (x.bytes.take loc.length) (split_at a) c
      (by simp [List.take_eq_take_iff])
    rwa [← d] at this

theorem serveMemory_iff {π : Type} [DecidableEq π] {m m' : Memory π} {i e} :
    (∃ k, serveMemory p m i k e = some m') ↔ m.Serve p i e m' := by
  constructor
  · intro ⟨k, h⟩
    unfold serveMemory at h
    split at h <;> try simp only [provided_some, Bool.and_eq_true, Bool.or_eq_true,
      Option.some.injEq, Bool.not_eq_true'] at h
    · exact h.2 ▸ .load _ h.1.1 h.1.2
    · exact h ▸ .store ..
    · exact h.2 ▸ .rmw _ _ h.1.1 h.1.2
    · exact h ▸ .buffered _
    · exact h.2 ▸ .lfence h.1
    · exact h.2 ▸ .drain h.1
    · exact h ▸ .discardPrefetch
    · exact h ▸ .discardRewritten
    · exact serveFetch_sound h
    · exact h ▸ .prefetch _
    · exact h.2 ▸ h.1.elim (.walkRead _) fun a => .walkReadPastBuffer _ a.1 a.2
    · exact h.2 ▸ .walkUpdate _ h.1.1 h.1.2
  · intro h
    cases h with
    | fetchEarly newer _ _ _ a b c =>
      exact ⟨newer.length + 2,
        by simp [serveMemory, serveFetch, provided_some, a, b, Bytes.loc, ← c, -List.map_take]⟩
    | fetchKeeping | fetchPatched | fetchRewritten | fetchUnsettled =>
      exact ⟨1, by
        simp [serveMemory, serveFetch, provided_some, -List.any_eq_true, -List.any_flatMap, *]⟩
    | _ => exact ⟨0, by simp [serveMemory, serveFetch, provided_some, *]⟩

theorem serveMemory_device {π : Type} [DecidableEq π] {m : Memory π} {i k} (e : DeviceAccess) :
    serveMemory p m i k e.event = serveMemory p m i 0 e.event := by
  rcases e with _ | _ | _ | f <;> first | rfl | (cases f <;> rfl)

theorem internal_iff {π : Type} [DecidableEq π] {m m' : Memory π} {i} :
    m.Internal p i m' ↔ ∃ k, propagate p m i k = some m' ∨ repeatStore p m i k = some m' := by
  constructor
  · intro h
    cases h with
    | propagate o _ _ a b => exact ⟨o.length, .inl (by simpa [propagate, provided_some, a] using b)⟩
    | repeatStore o _ _ a b c d =>
      exact ⟨o.length, .inr (by simpa [repeatStore, provided_some, a, c, d] using b)⟩
  · rintro ⟨k, h | h⟩
    · simp only [propagate, bind, Option.bind_eq_some_iff, provided_some] at h
      obtain ⟨e, a, b, rfl⟩ := h
      exact .propagate _ _ _ (split_at a) b
    · simp only [repeatStore, bind, Option.bind_eq_some_iff, provided_some, Bool.and_eq_true] at h
      obtain ⟨e, a, ⟨⟨b, c⟩, d⟩, rfl⟩ := h
      exact .repeatStore _ _ _ (split_at a) b c d

def Oracle.blank : Oracle := ⟨0, false, none, none, 0#64, .noWalk⟩

def Oracle.value {w : Nat} (v : Bits w) : Oracle := { blank with number := v.toNat }

theorem Oracle.ofNat_value {w : Nat} (v : Bits w) : Bits.ofNat w (value v).number = v := by
  simp [value]

theorem platformAnswer_onto {q : PlatformReq} (a : q.Ans) : ∃ x, platformAnswer x q = a := by
  cases q with
  | portIn => exact ⟨.value a, Oracle.ofNat_value a⟩
  | readMsr | random => exact ⟨{ Oracle.blank with register := _ }, rfl⟩
  | tlbsync => exact ⟨{ Oracle.blank with flag := _ }, rfl⟩
  | clock => exact ⟨{ Oracle.blank with number := _ }, rfl⟩
  | _ => exact ⟨.blank, rfl⟩

theorem answer_sound {cpu ram c x q a e c'} (h : answer p cpu ram c x q = some (a, e, c')) :
    Processor.Answer p cpu ram c q a e c' := by
  cases q with
  | any => obtain ⟨b, ⟨⟩⟩ := provided_some.1 h; exact .any (leb_iff.1 b)
  | choice => obtain ⟨b, ⟨⟩⟩ := provided_some.1 h; exact .choice b
  | translate =>
    rw [answer] at h
    split at h <;> obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    · exact .translate (.guest (GuestTlb.translate_iff.2 ⟨_, _, b⟩) (by simp [*]))
    · exact .translate (.host (Tlb.translate_sound b) (by simp_all))
  | translatePhysical =>
    obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    exact .translatePhysical (.guest (GuestTlb.translate_iff.2 ⟨_, _, b⟩) (Bool.or_true _))
  | _ => cases h; constructor

theorem answer_complete {cpu ram c q a e c'} (h : Processor.Answer p cpu ram c q a e c') :
    ∃ x, answer p cpu ram c x q = some (a, e, c') := by
  cases h with
  | any b => exact ⟨{ Oracle.blank with number := _ }, provided_some.2 ⟨leb_iff.2 b, rfl⟩⟩
  | choice b => exact ⟨{ Oracle.blank with flag := _ }, provided_some.2 ⟨b, rfl⟩⟩
  | translate h =>
    cases h with
    | host h g =>
      dsimp only at g
      obtain ⟨entry, k, hk⟩ := Tlb.translate_complete h
      exact ⟨{ Oracle.blank with entry := entry, lookup := k }, by simp [answer, g, hk]⟩
    | guest h g =>
      obtain ⟨entry, k, hk⟩ := GuestTlb.translate_iff.1 h
      exact ⟨{ Oracle.blank with entry := entry, lookup := k },
        by simp_all [answer, lookUpForGuest, Lookup.linear?]⟩
  | translatePhysical h =>
    cases h with | guest h =>
    obtain ⟨entry, k, hk⟩ := GuestTlb.translate_iff.1 h
    exact ⟨{ Oracle.blank with entry := entry, lookup := k }, by simp [answer, lookUpForGuest, hk]⟩
  | fetch => exact ⟨{ Oracle.blank with code := _ }, rfl⟩
  | load | rmw => exact ⟨.value _, by rw [answer, Oracle.ofNat_value]⟩
  | @platform _ a => obtain ⟨x, rfl⟩ := platformAnswer_onto a; exact ⟨x, rfl⟩
  | _ => exact ⟨.blank, rfl⟩

theorem execute_sound {isa cpu ram c x e c'}
    (h : Interp.execute isa p cpu ram c x c.status = some (e, c')) :
    Processor.Step isa p cpu ram c e c' := by
  unfold Interp.execute at h
  split at h
  next s => cases h; exact .start s
  next s => cases h; exact .wake s
  next s => cases h; exact .commit s
  next s => cases h; exact .stop s
  next s => cases h; exact .resume s
  next s => cases h; exact .raise s
  next s =>
    obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    exact .answer s (answer_sound b)
  next => cases h

theorem stepCore_iff {isa cpu ram c e c'} :
    Processor.Step isa p cpu ram c e c' ↔ ∃ a, stepProcessor isa p cpu ram c a = some (e, c') := by
  constructor
  · intro h
    cases h with
    | start a | commit a | stop a | resume a | wake a | raise a =>
      exact ⟨.execute .blank, by rw [stepProcessor, a]; rfl⟩
    | answer a b =>
      obtain ⟨x, hx⟩ := answer_complete b
      exact ⟨.execute x, by simp [stepProcessor, Interp.execute, a, hx]⟩
    | interrupt a b =>
      obtain ⟨x, hx⟩ := accept_iff.1 b
      exact ⟨.interrupt x, by simp [stepProcessor, provided_some, a, hx]⟩
    | receive => exact ⟨.receive _, rfl⟩
    | @lose page a b => exact ⟨.lose page, by simp only [stepProcessor, a, b]; rfl⟩
    | walk a =>
      cases a with
      | host a g =>
        dsimp only at g
        obtain ⟨entry, k, hk⟩ := Tlb.fill_iff.1 a
        exact ⟨.walk entry k, by simp [stepProcessor, guardThen, g, hk]⟩
      | guest a g =>
        dsimp only at g
        obtain ⟨entry, k, hk⟩ := GuestTlb.fill_iff.1 a
        exact ⟨.guestWalk entry k, by simp [stepProcessor, guardThen, g, hk]⟩
    | setDirty a b x =>
      cases b with
      | host b g =>
        dsimp only at g
