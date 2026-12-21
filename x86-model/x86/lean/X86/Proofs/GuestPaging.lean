-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.EarlyReads
public import X86.Proofs.Paging

/-! The paging rules for guests: monotone in the profile, and equal to their interpreter. -/

@[expose] public section
namespace X86.GuestTlb

variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {g g' : GuestTlb}
  {site : GuestUse} {t t' : Tlb} {x : GuestAccess} {l : Lookup} {m : MemEvent} {e : Option MemEvent} {a : Translation}

theorem Resolve.mono (le : p.Le q) (h : Resolve p cpu isRam r g site x e a) :
    Resolve q cpu isRam r g site x e a := by
  cases h with
  | unnested h => exact .unnested h
  | beyond _ h1 h2 => exact .beyond _ h1 h2
  | misplacedTable _ _ h1 h2 h3 => exact .misplacedTable _ _ h1 h2 h3
  | hit _ _ h1 h2 h3 =>
    exact .hit _ _ h1 h2 (Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h3).imp_right (le _ _)))
  | fault _ _ _ _ h1 h2 h3 => exact .fault _ _ _ _ h1 h2 h3
  | stale w _ h0 h1 h2 =>
    exact .stale _ _ (by have := le .spuriousPageFault true; cases h : w.failed <;> simp_all) h1 h2
  | logFull _ h1 h2 => exact .logFull _ h1 h2
  | largeApic h => exact .largeApic h
  | wideTable h => exact .wideTable h

theorem Translate.mono (le : p.Le q) (h : Translate p cpu isRam r g l e a g') :
    Translate q cpu isRam r g l e a g' := by
  cases h with
  | markRefused => apply Translate.markRefused <;> assumption
  | pageFault h1 h2 => exact .pageFault (h1.mono le) h2
  | nested _ h1 h2 h3 => exact .nested _ h1 (h2.mono le) h3

theorem SetNestedDirty.mono (le : p.Le q) (h : SetNestedDirty p cpu r g x m g') :
    SetNestedDirty q cpu r g x m g' := by
  cases h with
  | mark => apply SetNestedDirty.mark <;> assumption
  | apart old _ _ page _ _ h =>
    have := le _ _ h; apply SetNestedDirty.apart old (page := page) <;> assumption

theorem Fill.mono (le : p.Le q) (h : Fill p cpu r g m g') : Fill q cpu r g m g' := by
  cases h with
  | guest h1 h2 => exact .guest (h1.mono le) h2
  | extend _ _ _ _ h1 h2 h3 => 
    exact .extend _ _ _ _ h1 h2 (by simpa using (Bool.or_eq_true_iff.1 h3).imp (by simp) (le _ _))
  | setAccessed _ _ _ _ h1 h2 h3 h4 h5 => exact .setAccessed _ _ _ _ h1 h2 h3 h4 h5
  | tableDirty _ _ h1 h2 h3 => exact .tableDirty _ _ h1 h2 (h3.mono le)

theorem SetDirty.mono {n} (le : p.Le q) (h : SetDirty p cpu r g l n m g') :
    SetDirty q cpu r g l n m g' := by
  cases h with
  | guest h1 h2 h3 => exact .guest (h1.mono le) h2 h3
  | apart h1 h2 => exact .apart (h1.mono le) h2
  | nested _ h1 h2 => exact .nested _ h1 (h2.mono le)

theorem linear?_some {y} : l.linear? = some y ↔ l = .linear y.1 y.2 := by
  cases l <;> simp [Lookup.linear?, Prod.ext_iff]

theorem serves_some {w : NestedWalk} {page} (h : w.serves x = some page) :
    w.result = .page page ∧ w.faultCause x site = none := by
  unfold NestedWalk.serves at h
  split at h
  next f =>
    split at h <;> cases h
    simp_all [NestedWalk.faultCause]
  next => cases h

theorem resolve_iff : Resolve p cpu isRam r g site x e a ↔
    ∃ y c, resolve p cpu isRam r g y site x c = some (e, a) := by
  constructor
  · intro h
    cases h with
    | unnested h => exact ⟨0, .noWalk, by simp [resolve, unwalked, h]⟩
    | beyond _ h1 h2 => exact ⟨0, .noWalk, by simp [resolve, unwalked, guardThen, h1, h2]⟩
    | misplacedTable w tb h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      refine ⟨0, .cached k, ?_⟩
      simp only
        [resolve, consult, NestedWalk.faultCause, bind, hk, Option.bind_some, h2, h3, ite_self]
      rfl
    | hit w pg h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨0, .cached k, by
        simp only [resolve, consult, bind, Option.bind_some, serves_some (site := site) h2, *]; rfl⟩
    | fault w tb y cause h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨y, .fault k, by simp [resolve, WalkResult.table?, *]⟩
    | stale w cause h0 h1 h2 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨0, .cached k, by simp only [resolve, consult, bind, Option.bind_some, *]; rfl⟩
    | logFull w h1 h2 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨0, .logFull k, by simp only [resolve, bind, Option.bind_some, *]; rfl⟩
    | largeApic h => exact ⟨0, .largeApic, by simp only [resolve, h]; rfl⟩
    | wideTable h => exact ⟨0, .wideTable, by simp only [resolve, h]; rfl⟩
  · rintro ⟨y, c, h⟩
    cases c <;> simp only [resolve, bind, pure, Option.bind_eq_some_iff, Prod.mk.injEq,
      Option.some.injEq, WalkResult.table?_some, reduceCtorEq] at h
    · obtain ⟨b, h, rfl, rfl⟩ := h
      unfold unwalked at h
      split at h
      · cases h; exact .unnested ‹_›
      · obtain ⟨wide, rfl⟩ := provided_some.1 h
        exact .beyond _ ‹_› (by simpa using wide)
    · obtain ⟨w, hw, b, h, rfl, rfl⟩ := h
      have hw := List.mem_of_getElem? hw
      unfold consult at h
      split at h <;> simp only [provided_some, Bool.not_eq_true', Option.bind_eq_some_iff] at h
      · obtain ⟨h, rfl⟩ := h; exact .stale _ _ h hw ‹_›
      · obtain ⟨h, rfl⟩ := h; exact .misplacedTable _ _ hw ‹_› h
      · obtain ⟨_, h, k, rfl⟩ := h; exact .hit _ _ hw h k
    · obtain ⟨w, hw, tb, h1, cause, h2, rfl, rfl⟩ := h
      exact .fault _ _ _ _ (List.mem_of_getElem? hw) h1 h2
    · obtain ⟨w, hw, h⟩ := h
      obtain ⟨holds, same⟩ := provided_some.1 h
      cases same
      exact .logFull _ (List.mem_of_getElem? hw) holds
    · obtain ⟨holds, same⟩ := provided_some.1 h
      cases same
      exact .largeApic holds
    · obtain ⟨holds, same⟩ := provided_some.1 h
      cases same
      exact .wideTable holds

theorem translate_iff : Translate p cpu isRam r g l e a g' ↔
    ∃ y c, translate p cpu isRam r g y l c = some (e, a, g') := by
  constructor
  · intro h
    cases h with
    | markRefused w tb y v pg _ _ h1 h2 h3 h4 h5 =>
      subst h4
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h5
      refine ⟨y, .markRefused j k, ?_⟩
      simp only [translate, Lookup.linear?, WalkResult.table?, bind, Option.bind_some, *]
      rfl
    | pageFault h1 h2 =>
      obtain ⟨y, c, hc⟩ := Tlb.translate_complete h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .placed c k,
        by simp [translate, Lookup.linear?, guardThen, Translation.isPageFault, hc, hk]⟩
    | nested _ h1 h2 h3 =>
      obtain ⟨y, c, hc⟩ := resolve_iff.1 h2
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      refine ⟨y, .nested k c, ?_⟩
      simp only [translate, bind, hk, hc, Option.bind_some, h3]
      rfl
  · rintro ⟨y, c, h⟩
    cases c <;> simp only [translate, bind, Option.bind_eq_some_iff, Prod.mk.injEq, provided_some,
      linear?_some, reduceCtorEq, WalkResult.table?_some] at h
    · obtain ⟨_, rfl, ⟨_, b, _⟩, h1, _, h2, h3, rfl, rfl, rfl⟩ := h
      cases b <;> cases h3
      exact .pageFault (Tlb.translate_sound h1) (List.mem_of_getElem? h2)
    · obtain ⟨_, h1, _, h2, h3, rfl, rfl, rfl⟩ := h
      exact .nested _ (List.mem_of_getElem? h1) (resolve_iff.2 ⟨_, _, h2⟩) h3
    · obtain ⟨_, rfl, _, h1, _, h2, _, h3, _, h4, _, h5, h6, rfl, rfl, rfl⟩ := h
      exact .markRefused _ _ _ _ _ _ _ (List.mem_of_getElem? h1) h2 h6 rfl
        (List.mem_of_getElem? h3) h4 h5

theorem dirty_iff : SetNestedDirty p cpu r g x m g' ↔ ∃ y k, setNestedDirty p cpu r g y x k =
    some (m, g') := by
  constructor
  · intro h
    cases h with
    | mark w tb pg y h1 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact
        ⟨y, .mark k, by simp [setNestedDirty, guardThen, WalkResult.table?, WalkResult.page?, *]⟩
    | apart o w tb pg now y _ h1 _ _ _ h2 =>
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .apart j k, by
        simp_all [setNestedDirty, guardThen, WalkResult.table?, WalkResult.page?]⟩
  · rintro ⟨y, c, h⟩
    cases c <;> simp only
      [setNestedDirty, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      WalkResult.table?_some, WalkResult.page?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
    · obtain ⟨w, hk, tb, h2, pg, h5, ⟨⟨⟨h3, h4⟩, h6⟩, h7⟩, rfl, rfl⟩ := h
      exact .mark _ _ _ _ (List.mem_of_getElem? hk) h2 h3 h4 h5 h6 h7
    · obtain ⟨_, ho, _, h1, _, hw, _, h2, _, h3, ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, rfl, rfl⟩ := h
      exact .apart _ _ _ _ _ _ h4 (List.mem_of_getElem? ho) h1 h5 h6 (List.mem_of_getElem? hw) h2 h7
        h8 h3

theorem fill_iff : Fill p cpu r g m g' ↔ ∃ y c, fill p cpu r g y c = some (m, g') := by
  constructor
  · intro h
    cases h with
    | guest h1 h2 =>
      obtain ⟨y, c, hc⟩ := Tlb.fill_iff.1 h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .guest c k, by simp [fill, hc, hk]⟩
    | extend w tb b y h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨y, .extend k b, by simp only [fill, WalkResult.table?, bind, Option.bind_some, *]; rfl⟩
