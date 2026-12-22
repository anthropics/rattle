



































        (List.mem_of_getElem? h3) h4 h5
        [resolve, consult, NestedWalk.faultCause, bind, hk, Option.bind_some, h2, h3, ite_self]
        by simp [setDirty, Lookup.linear?, guardThen, h3, hc, hk]⟩
        by simp [translate, Lookup.linear?, guardThen, Translation.isPageFault, hc, hk]⟩
        exact .beyond _ ‹_› (by simpa using wide)
        exact ⟨.fill e a, by simp [ReadAhead.step, guardThen, *]⟩
        exact ⟨.guestFill e a, by simp [ReadAhead.step, guardThen, *]⟩
        h8 h3
        obtain ⟨e, a, h⟩ := GuestTlb.fill_iff.1 h2
        obtain ⟨e, a, h⟩ := Tlb.fill_iff.1 h2
        simp only [resolve, consult, bind, Option.bind_some, serves_some (site := site) h2, *]; rfl⟩
        simp_all [setNestedDirty, guardThen, WalkResult.table?, WalkResult.page?]⟩
        ⟨y, .mark k, by simp [setNestedDirty, guardThen, WalkResult.table?, WalkResult.page?, *]⟩
      [setDirty, bind, pure, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      [setNestedDirty, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      b = w.entryAddress table la ∧ level = w.level := by
      cases b <;> cases h3
      cases h2 with
      cases h2 with | guest h2 =>
      cases same
      cases same
      cases same
      exact
      exact .apart (Tlb.mark_iff.2 ⟨_, _, _, h1⟩) (List.mem_of_getElem? h2)
      exact .apart _ _ _ _ _ _ h4 (List.mem_of_getElem? ho) h1 h5 h6 (List.mem_of_getElem? hw) h2 h7
      exact .dirty _ _ _ h0 (.guest (GuestTlb.mark_iff.2 ⟨_, _, g.2, h1⟩) g.1)
      exact .extend _ _ _ _ (List.mem_of_getElem? hw) h1 h2
      exact .fault _ _ _ _ (List.mem_of_getElem? hw) h1 h2
      exact .fill _ _ _ h0 (.guest (GuestTlb.fill_iff.2 ⟨_, _, h1⟩) g)
      exact .fill _ _ _ h0 (.host (Tlb.fill_iff.2 ⟨_, _, h1⟩) g)
      exact .guest (Tlb.fill_iff.2 ⟨_, _, h1⟩) (List.mem_of_getElem? h2)
      exact .guest (Tlb.translate_sound h1) (List.mem_of_getElem? h2) (by simpa using h3)
      exact .largeApic holds
      exact .logFull _ (List.mem_of_getElem? hw) holds
      exact .mark _ _ _ _ (List.mem_of_getElem? hk) h2 h3 h4 h5 h6 h7
      exact .markRefused _ _ _ _ _ _ _ (List.mem_of_getElem? h1) h2 h6 rfl
      exact .nested _ (List.mem_of_getElem? h1) (dirty_iff.2 ⟨_, _, h2⟩)
      exact .nested _ (List.mem_of_getElem? h1) (resolve_iff.2 ⟨_, _, h2⟩) h3
      exact .pageFault (Tlb.translate_sound h1) (List.mem_of_getElem? h2)
      exact .read _ _ _ _ _ _ _ h0 (List.mem_of_getElem? hw) (by simp [h2])
      exact .setAccessed _ _ _ _ (List.mem_of_getElem? hw) h1 h2 h3 h4
      exact .tableDirty _ _ (List.mem_of_getElem? h1) h3 (dirty_iff.2 ⟨_, _, h2⟩)
      exact .watch _ _ _ (List.mem_of_getElem? hw)
      exact .wideTable holds
      exact ⟨.dirty e a, by simp [ReadAhead.step, guardThen, *]⟩
      exact ⟨.read k la values missed code, by simp [ReadAhead.step, provided_some, *]⟩
      exact ⟨.watch k e, by simp [ReadAhead.step, *]⟩
      exact ⟨0, .cached k, by
      exact ⟨0, .cached k, by simp only [resolve, consult, bind, Option.bind_some, *]; rfl⟩
      exact ⟨0, .logFull k, by simp only [resolve, bind, Option.bind_some, *]; rfl⟩
      exact ⟨y, .apart i j k, rfl, by simp [setDirty, Lookup.linear?, hc, hk]⟩
      exact ⟨y, .apart j k, by
      exact ⟨y, .extend k b, by simp only [fill, WalkResult.table?, bind, Option.bind_some, *]; rfl⟩
      exact ⟨y, .fault k, by simp [resolve, WalkResult.table?, *]⟩
      exact ⟨y, .guest c k, by simp [fill, hc, hk]⟩
      exact ⟨y, .guest c k, rfl,
      exact ⟨y, .nested j k, rfl, by simp [setDirty, *]⟩
      exact ⟨y, .placed c k,
      exact ⟨y, .setAccessed k b, by simp [fill, provided_some, WalkResult.table?, *]⟩
      exact ⟨y, .tableDirty l j k, by simp [fill, provided_some, *]⟩
      have hw := List.mem_of_getElem? hw
      linear?_some, reduceCtorEq, WalkResult.table?_some] at h
      List.mem_singleton, reduceCtorEq, List.mem_ite_nil_right] at placed
      obtain ⟨e, a, _, h⟩ := GuestTlb.mark_iff.1 h2
      obtain ⟨holds, same⟩ := provided_some.1 h
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h5
      obtain ⟨y, c, hc⟩ := resolve_iff.1 h2
      obtain ⟨y, c, hc⟩ := Tlb.fill_iff.1 h1
      obtain ⟨y, c, hc⟩ := Tlb.translate_complete h1
      obtain ⟨y, c, hc⟩ := Tlb.translate_complete h1
      obtain ⟨y, i, j, hc⟩ := Tlb.mark_iff.1 h1
      obtain ⟨y, k, hk⟩ := dirty_iff.1 h2
      obtain ⟨y, k, hk⟩ := dirty_iff.1 h3
      Option.some.injEq, linear?_some] at h
      Option.some.injEq, WalkResult.table?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
      Option.some.injEq, WalkResult.table?_some, reduceCtorEq] at h
      Prod.mk.injEq, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true', leb_iff] at h
      refine ⟨0, .cached k, ?_⟩
      refine ⟨y, .markRefused j k, ?_⟩
      refine ⟨y, .nested k c, ?_⟩
      rfl
      rfl
      rfl
      simp only
      simp only [translate, bind, hk, hc, Option.bind_some, h3]
      simp only [translate, Lookup.linear?, WalkResult.table?, bind, Option.bind_some, *]
      split at h
      split at h <;> simp only [provided_some, Bool.not_eq_true', Option.bind_eq_some_iff] at h
      subst h4
      unfold consult at h
      unfold unwalked at h
      WalkResult.table?_some, WalkResult.page?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
      | guest h2 =>
      | host h2 =>
      · cases h; exact .unnested ‹_›
      · obtain ⟨_, h, k, rfl⟩ := h; exact .hit _ _ hw h k
      · obtain ⟨h, rfl⟩ := h; exact .misplacedTable _ _ hw ‹_› h
      · obtain ⟨h, rfl⟩ := h; exact .stale _ _ h hw ‹_›
      · obtain ⟨wide, rfl⟩ := provided_some.1 h
    (h : GuestTlb.Translate p cpu ram r g l (some e) a g') :
    (h : ReadAhead.Step p cpu isRam r la acc u old m u' x) :
    (o : r.inGuest = false) :
    (o : r.inGuest = false) : ∃ w ∈ u.tlb.lookup r la, ∃ table, w.result = .table table ∧
    cases c <;> simp only
    cases c <;> simp only
    cases c <;> simp only [fill, bind, pure, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
    cases c <;> simp only [ReadAhead.step, bind, pure, Option.bind_eq_some_iff, provided_some,
    cases c <;> simp only [resolve, bind, pure, Option.bind_eq_some_iff, Prod.mk.injEq,
    cases c <;> simp only [translate, bind, Option.bind_eq_some_iff, Prod.mk.injEq, provided_some,
    cases e <;> rfl
    cases h <;> exact placed_paging placed
    cases h with
    cases h with
    cases h with
    cases h with
    cases h with
    cases h with
    cases x <;> simp only [GuestTlb.placesOf, List.mem_map, Option.some.injEq, exists_eq_right,
    e'.paging = e.paging := by
    e.paging = true := by
    exact .extend _ _ _ _ h1 h2 (by simpa using (Bool.or_eq_true_iff.1 h3).imp (by simp) (le _ _))
    exact .hit _ _ h1 h2 (Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h3).imp_right (le _ _)))
    exact .stale _ _ (by have := le .spuriousPageFault true; cases h : w.failed <;> simp_all) h1 h2
    generalize Translation.pageFault _ = a at h
    have := le _ _ h; apply SetNestedDirty.apart old (page := page) <;> assumption
    m.paging = true := by
    obtain ⟨_, _, _, _, rfl⟩ := h
    ReadAhead.Step p cpu isRam r la acc u old m u' x ↔
    ReadAhead.Step q cpu isRam r la acc u old m u' x := by
    replace placed := placed.2
    Resolve q cpu isRam r g site x e a := by
    SetDirty q cpu r g l n m g' := by
    SetNestedDirty q cpu r g x m g' := by
    simp_all [NestedWalk.faultCause]
    some (m, g') := by
    split at h <;> cases h
    Translate q cpu isRam r g l e a g' := by
    Translate q cpu isRam r u l e a u'
    w.result = .page page ∧ w.faultCause x site = none := by
    | apart h1 h2 =>
    | apart o w tb pg now y _ h1 _ _ _ h2 =>
    | beyond _ h1 h2 => exact ⟨0, .noWalk, by simp [resolve, unwalked, guardThen, h1, h2]⟩
    | dirty y _ _ h1 h2 =>
    | extend w tb b y h1 h2 h3 =>
    | fault w tb y cause h1 h2 h3 =>
    | fill y _ _ h1 h2 =>
    | guest h1 h2 =>
    | guest h1 h2 h3 =>
    | hit w pg h1 h2 h3 =>
    | largeApic h => exact ⟨0, .largeApic, by simp only [resolve, h]; rfl⟩
    | logFull w h1 h2 =>
    | mark w tb pg y h1 =>
    | markRefused w tb y v pg _ _ h1 h2 h3 h4 h5 =>
    | misplacedTable w tb h1 h2 h3 =>
    | nested _ h1 h2 =>
    | nested _ h1 h2 h3 =>
    | pageFault h1 h2 =>
    | read y w la b values missed code h0 h1 h2 =>
    | setAccessed w tb b y h1 h2 h3 h4 h5 =>
    | stale w cause h0 h1 h2 =>
    | tableDirty l _ h1 h2 h3 =>
    | unnested h => exact ⟨0, .noWalk, by simp [resolve, unwalked, h]⟩
    | watch b level e h =>
    | wideTable h => exact ⟨0, .wideTable, by simp only [resolve, h]; rfl⟩
    · obtain ⟨_, h1, _, h2, h3, rfl, rfl, rfl⟩ := h
    · obtain ⟨_, h1, _, h2, h3, rfl⟩ := h
    · obtain ⟨_, h1, _, h2, rfl, rfl⟩ := h
    · obtain ⟨_, h1, h2⟩ := h
    · obtain ⟨_, ho, _, h1, _, hw, _, h2, _, h3, ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, rfl, rfl⟩ := h
    · obtain ⟨_, rfl, _, h1, _, h2, _, h3, _, h4, _, h5, h6, rfl, rfl, rfl⟩ := h
    · obtain ⟨_, rfl, _, h1, _, h2, rfl, rfl⟩ := h
    · obtain ⟨_, rfl, ⟨_, b, _⟩, h1, _, h2, h3, rfl, rfl, rfl⟩ := h
    · obtain ⟨_, rfl, ⟨_, b, _⟩, h1, _, rfl, _, h2, h3, rfl, rfl⟩ := h
    · obtain ⟨b, h, rfl, rfl⟩ := h
    · obtain ⟨holds, same⟩ := provided_some.1 h
    · obtain ⟨holds, same⟩ := provided_some.1 h
    · obtain ⟨w, hk, tb, h2, pg, h5, ⟨⟨⟨h3, h4⟩, h6⟩, h7⟩, rfl, rfl⟩ := h
    · obtain ⟨w, hw, b, h, rfl, rfl⟩ := h
    · obtain ⟨w, hw, h⟩ := h
    · obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
    · obtain ⟨w, hw, tb, h1, cause, h2, rfl, rfl⟩ := h
    · obtain ⟨w, hw, tb, h1, h2, rfl, rfl⟩ := h
    · obtain ⟨w, hw, tb, h1, ⟨⟨h2, h3⟩, h4⟩, rfl, rfl⟩ := h
    · obtain ⟨y, h0, w, hw, h2, rfl, rfl, rfl⟩ := h
    · obtain ⟨y, h0, z, h1, g, rfl, rfl, rfl⟩ := h
    · obtain ⟨y, h0, z, h1, g, rfl, rfl, rfl⟩ := h
    · obtain ⟨y, h0, z, h1, g, rfl, rfl, rfl⟩ := h
    ∃ c, ReadAhead.step p cpu isRam r la acc u old c = some (m, u', x) := by
    ∃ la acc t, Tlb.SetDirty p cpu r la acc u.tlb m t ∧ u' = { u with tlb := t } := by
    ∃ t, Tlb.Fill p cpu r u.tlb m t ∧ u' = { u with tlb := t } := by
    ∃ t, Tlb.Translate p cpu isRam r la acc u.tlb e a t ∧ u' = { u with tlb := t } := by
    ∃ y c, c.isNested = n ∧ setDirty p cpu r g y l c = some (m, g') := by
    ∃ y c, resolve p cpu isRam r g y site x c = some (e, a) := by
    ∃ y c, translate p cpu isRam r g y l c = some (e, a, g') := by
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases l <;> simp [Lookup.linear?, Prod.ext_iff]
  constructor
  constructor
  constructor
  constructor
  constructor
  constructor
  exact ⟨w, held, _, ‹_›, rfl, rfl⟩
  next => cases h
  next f =>
  obtain ⟨h⟩ | ⟨h⟩ := h
  obtain ⟨h⟩ | ⟨h⟩ := h
  obtain ⟨h⟩ | ⟨h⟩ := h
  obtain ⟨w, held, h⟩ := h
  simp only [entries, o, Tlb.entries, Bool.false_eq_true, if_false, List.mem_filterMap] at h
  simp only [GuestTlb.places] at h
  split at h
  split at h
  split at h <;> cases h
  unfold NestedWalk.serves at h
  {l : Lookup} {m : MemEvent} {e : Option MemEvent} {a : Translation}
  {site : GuestUse} {t t' : Tlb} {x : GuestAccess} {l : Lookup} {m : MemEvent} {e : Option MemEvent} {a : Translation}
  | .guest h i => .guest (h.mono le) i
  | .guest h i => .guest (h.mono le) i
  | .guest h i => .guest (h.mono le) i
  | .host h o => .host (h.mono le) o
  | .host h o => .host (h.mono le) o
  | .host h o => .host (h.mono le) o
  | .walkRead _ _ | .walkUpdate _ => true
  | @pageFault _ _ x _ _ _ h placed =>
  | _ => exact fun _ => id
  | _ => false
  | _ => rfl
  | apart h placed => cases h; exact placed_paging placed
  | apart h1 h2 => exact .apart (h1.mono le) h2
  | apart old _ _ page _ _ h =>
  | beyond _ h1 h2 => exact .beyond _ h1 h2
  | dirty _ _ _ h1 h2 => exact .dirty _ _ _ h1 (h2.mono le)
  | extend _ _ _ _ h1 h2 h3 => 
  | fault _ _ _ _ h1 h2 h3 => exact .fault _ _ _ _ h1 h2 h3
  | fill _ _ _ h1 h2 => exact .fill _ _ _ h1 (h2.mono le)
  | guest _ i => simp [o, Lookup.linear?] at i
  | guest _ i => simp [o] at i
  | guest _ i => simp [o] at i
  | guest h placed => cases h <;> exact placed_paging placed
  | guest h placed => cases h <;> exact placed_paging placed
  | guest h1 h2 => exact .guest (h1.mono le) h2
  | guest h1 h2 h3 => exact .guest (h1.mono le) h2 h3
  | hit _ _ h1 h2 h3 =>
  | host _ _ _ held => exact fun _ m => held ▸ List.mem_append.2 ((List.mem_append.1 m).imp_right (.tail _))
  | host h => exact ⟨_, _, _, h, rfl⟩
  | host h => exact ⟨_, h, rfl⟩
  | host h => exact ⟨_, h, rfl⟩
  | largeApic h => exact .largeApic h
  | logFull _ h1 h2 => exact .logFull _ h1 h2
  | mark => apply SetNestedDirty.mark <;> assumption
  | markRefused => apply Translate.markRefused <;> assumption
  | markRefused => rfl
  | misplacedTable _ _ h1 h2 h3 => exact .misplacedTable _ _ h1 h2 h3
  | nested _ _ h => cases h <;> rfl
  | nested _ _ h => cases h; rfl
  | nested _ h1 h2 => exact .nested _ h1 (h2.mono le)
  | nested _ h1 h2 h3 => exact .nested _ h1 (h2.mono le) h3
  | pageFault h1 h2 => exact .pageFault (h1.mono le) h2
  | read _ _ _ _ _ _ _ h1 h2 h3 => exact .read _ _ _ _ _ _ _ h1 h2 h3
  | setAccessed _ _ _ _ h1 h2 h3 h4 h5 => exact .setAccessed _ _ _ _ h1 h2 h3 h4 h5
  | stale w _ h0 h1 h2 =>
  | tableDirty _ _ _ _ h => cases h <;> rfl
  | tableDirty _ _ h1 h2 h3 => exact .tableDirty _ _ h1 h2 (h3.mono le)
  | unnested h => exact .unnested h
  | watch _ _ _ h => exact .watch _ _ _ h
  | wideTable h => exact .wideTable h
  · cases h <;> rfl
  · cases h <;> rfl
  · cases h; rfl
  · cases List.mem_singleton.1 h; rfl
  · exact guest_paging h
  · intro h
  · intro h
  · intro h
  · intro h
  · intro h
  · intro h
  · rintro ⟨c, h⟩
  · rintro ⟨y, c, h⟩
  · rintro ⟨y, c, h⟩
  · rintro ⟨y, c, h⟩
  · rintro ⟨y, c, h⟩
  · rintro ⟨y, c, rfl, h⟩
  · simp only [List.mem_filterMap, Option.map_eq_some_iff] at h
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Outside guests these are the rules of `Tlb`. -/
/-! The paging rules for guests: monotone in the profile, and equal to their interpreter. -/
@[expose] public section
def _root_.X86.MemEvent.paging : MemEvent → Bool
end X86.GuestTlb
end X86.Mmu
module
namespace X86.GuestTlb
namespace X86.Mmu
public import X86.Exec.EarlyReads
public import X86.Proofs.Paging
theorem _root_.X86.ReadAhead.Step.mono (le : p.Le q) {la acc old x}
theorem _root_.X86.ReadAhead.step_iff {la acc old x} :
theorem dirty_iff : SetNestedDirty p cpu r g x m g' ↔ ∃ y k, setNestedDirty p cpu r g y x k =
theorem entries_bare {la acc b level} (h : (b, level) ∈ u.entries cpu r la acc)
theorem Evict.subset (h : Evict u u') : ∀ w ∈ u'.tlb, w ∈ u.tlb := by
theorem Fill.bare (h : Fill p cpu r u m u') (o : r.inGuest = false) :
theorem Fill.mono (le : p.Le q) (h : Fill p cpu r g m g') : Fill q cpu r g m g' := by
theorem Fill.mono (le : p.Le q) : Fill p cpu r u m u' → Fill q cpu r u m u'
theorem Fill.paging (h : Fill p cpu r u m u') : m.paging = true := by
theorem fill_iff : Fill p cpu r g m g' ↔ ∃ y c, fill p cpu r g y c = some (m, g') := by
theorem guest_paging {p cpu ram r g l e a g'}
theorem linear?_some {y} : l.linear? = some y ↔ l = .linear y.1 y.2 := by
theorem mark_iff {n} : SetDirty p cpu r g l n m g' ↔
theorem placed_paging {g : GuestTlb} {r e e'} (h : e' ∈ g.places r e) :
theorem Resolve.mono (le : p.Le q) (h : Resolve p cpu isRam r g site x e a) :
theorem resolve_iff : Resolve p cpu isRam r g site x e a ↔
theorem serves_some {w : NestedWalk} {page} (h : w.serves x = some page) :
theorem SetDirty.bare {n} (h : SetDirty p cpu r u l n m u') (o : r.inGuest = false) :
theorem SetDirty.mono {n} (le : p.Le q) (h : SetDirty p cpu r g l n m g') :
theorem SetDirty.mono {n} (le : p.Le q) : SetDirty p cpu r u l n m u' → SetDirty q cpu r u l n m u'
theorem SetDirty.paging {l b} (h : SetDirty p cpu r u l b m u') : m.paging = true := by
theorem SetNestedDirty.mono (le : p.Le q) (h : SetNestedDirty p cpu r g x m g') :
theorem Translate.bare {la acc} (h : Translate p cpu isRam r u (.linear la acc) e a u')
theorem Translate.mono (le : p.Le q) (h : Translate p cpu isRam r g l e a g') :
theorem Translate.mono (le : p.Le q) : Translate p cpu isRam r u l e a u' →
theorem Translate.paging {l a} (h : Translate p cpu isRam r u l (some m) a u') :
theorem translate_iff : Translate p cpu isRam r g l e a g' ↔
variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {g g' : GuestTlb}
variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {u u' : Mmu}
