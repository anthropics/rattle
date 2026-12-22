
















        exact .stalePermissions _ _ h.1 hw hf h.2 ‹_›
        simp only [Option.bind_eq_some_iff, provided_some, Bool.and_eq_true, Prod.mk.injEq] at h
      (Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_left (le _ _))) a b c
      Bool.not_eq_true', Prod.mk.injEq] at h
      cases hf : (w.next cpu r _ x).failed
      cases hf : w.failed
      exact .earlier v _ h0 h1 hv h2 h3 h4
      exact .setAccessed _ _ _ _ (List.mem_of_getElem? hw) h1 h2 h3 h4
      exact ⟨x, .extend k la, by simp [Tlb.fill, provided_some, WalkResult.table?, *]⟩
      exact ⟨x, .extend k la, by simp only [Tlb.fill, bind, hk, Option.bind_some, h0, h2, h3]; rfl⟩
      exact ⟨x, .setAccessed k la, by simp [Tlb.fill, provided_some, WalkResult.table?, *]⟩
      h7 h8 h9 h10
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      simp [Tlb.translate, provided_some, WalkResult.table?, WalkResult.page?, *]⟩
      simp only [Walk.permits, Bool.and_eq_true, Option.isNone_iff_eq_none] at h3; exact h3.2
      WalkResult.table?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
      · exact .extend _ _ _ _ (List.mem_of_getElem? hw) h1 hf
      · exact .failEarly _ _ _ _ (by simpa [hf] using h2) (List.mem_of_getElem? hw) h1 hf
      · exact .staleFailure _ _ hw hf (by simpa [hf] using h) ‹_›
      · obtain ⟨v, hv, h1, rfl, rfl⟩ := h; exact .external v h1 hv (by simp_all)
      · obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h; exact .spurious h1 ‹_› h2
      · simp only [hf, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
      ⟨⟨⟨⟨⟨⟨h0, h3⟩, h4⟩, hp⟩, h5⟩, h8⟩, h10⟩, rfl, rfl⟩
      ⟨⟨⟨⟨⟨⟨h0, h3⟩, h4⟩, hp⟩, h5⟩, h8⟩, h10⟩, rfl, rfl⟩
    (h : Tlb.translate p cpu isRam r la acc t x c = some (e, a, t')) :
    (le : p.allows .earlierVectorFirst → q.allows .earlierVectorFirst) (h : Accept p r a e b) :
    .dirty _ _ _ _ _ _ (le _ _ h0) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    Accept p r a ev a' ↔ ∃ x, accept p r a x = some (ev, a') := by
    Accept q r a e b := by
    Bool.and_eq_true,
    Bool.not_eq_true'] at h
    cases c <;> simp only [Tlb.fill, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
    cases h with
    cases h with
    cases x <;> simp only [accept, bind, Option.bind_eq_some_iff, provided_some, Bool.and_eq_true,
    exact .dirty _ _ _ _ _ _ h0 (List.mem_of_getElem? ho) h2 h3 h4 hp h5 (List.mem_of_getElem? hw)
    exact .failEarly _ _ _ _
    exact .fault _ _ _ _ (List.mem_of_getElem? hw) h1 h2
    exact .setDirty _ _ _ _ _ (List.mem_of_getElem? hw) h1 h3 h4 rfl h2 h5
    exact .tableOutsideRam _ _ _ (List.mem_of_getElem? hw) h1 h2
    exact ⟨0, .cached k, by simp [Tlb.translate, Tlb.consult, guardThen, *]⟩
    exact ⟨x, .fault k, by simp [Tlb.translate, WalkResult.table?, *]⟩
    exact ⟨x, .setDirty k, by
    exact ⟨x, j, k, o, hj, pg, h2, w, hk, tb, h7, now, h9,
    guardThen b a = some c ↔ b = true ∧ a = c := by
    have hf : w.faultCause r acc = none := by
    have hw := List.mem_of_getElem? hw
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h6
    Prod.mk.injEq, Option.some.injEq, WalkResult.table?_some, WalkResult.page?_some,
    refine ⟨0, .cached k, ?_⟩
    refine ⟨0, .cached k, ?_⟩
    refine ⟨0, .outsideRam k other, ?_⟩
    rfl
    rfl
    rfl
    simp only [Tlb.translate, Tlb.consult, bind, hk, Option.bind_some, h2, h3, h4]
    simp only [Tlb.translate, Tlb.consult, bind, hk, Option.bind_some, hf, h0, h2, h3, h4]
    simp only [Tlb.translate, WalkResult.table?, bind, hk, Option.bind_some, h2, h3]
    some x ↔ f = .table x := by
    split at h <;> simp only [provided_some, Bool.and_eq_true, Bool.not_eq_true', reduceCtorEq] at h
    subst h5
    Tlb.SetDirty p cpu r la acc t m t' → Tlb.SetDirty q cpu r la acc t m t'
    Tlb.Translate p cpu isRam r la acc t e a t' := by
    Tlb.Translate q cpu isRam r la acc t e a t' := by
    unfold Tlb.consult at h
    WalkResult.table?_some, WalkResult.page?_some, Bool.and_eq_true, Bool.not_eq_true']
    | diverted x => exact ⟨.diverted x, by simp [accept, provided_some, *]⟩
    | earlier _ v => exact ⟨.earlier v, by simp_all [accept, provided_some]⟩
    | extend w tb la x h1 h2 h3 =>
    | external => exact ⟨.vector, by simp [accept, provided_some, *]⟩
    | extInt => exact ⟨.extInt, by simp [accept, provided_some, *]⟩
    | failEarly w tb la x h0 h1 h2 h3 =>
    | ignoredInit => exact ⟨.ignoredInit, by simp [accept, provided_some, *]⟩
    | init => exact ⟨.init, by simp [accept, provided_some, *]⟩
    | nmi => exact ⟨.nmi, by simp [accept, provided_some, *]⟩
    | setAccessed w tb la x h1 h2 h3 h4 h5 =>
    | sipi => exact ⟨.sipi, by simp [accept, provided_some, *]⟩
    | spurious => exact ⟨.vector, by simp [accept, provided_some, *]⟩
    | user => exact ⟨.user, by simp [accept, provided_some, *]⟩
    · obtain ⟨h, rfl⟩ := h
    · obtain ⟨h, rfl⟩ := h; exact .tableOutsideRam _ _ _ hw ‹_› h
    · obtain ⟨h1, rfl, rfl⟩ := h; exact .diverted _ h1
    · obtain ⟨v, h1, ⟨h0, h2⟩, rfl, rfl⟩ := h; exact .sipi v h0 h1 h2
    · obtain ⟨v, hv, h1, rfl, rfl⟩ := h; exact .extInt v h1 hv
    · obtain ⟨v, hv, ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, rfl, rfl⟩ := h
    · obtain ⟨w, hw, tb, h1, h2, rfl, rfl⟩ := h
    · obtain ⟨w, hw, tb, h1, ⟨⟨h2, h3⟩, h4⟩, rfl, rfl⟩ := h
    · obtain ⟨⟨h0, h1⟩, rfl, rfl⟩ := h; exact .init h0 h1
    · obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h; exact .nmi h1 h2
    · obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h; exact .user h1 h2
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, rfl, rfl⟩ := h; exact .ignoredInit h0.1 h0.2 h1 h2
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, rfl⟩ := h; exact .hit _ _ hw ‹_› h0 h1 h2
    · split at h <;>
    ∃ x c, Tlb.translate p cpu isRam r la acc t x c = some (e, a, t') := by
    ∃ x j k, Tlb.setDirty p cpu r la acc t x j k = some (m, t') := by
  all_goals cases h
  cases b <;> simp [guardThen]
  cases c <;> simp only [Tlb.translate, bind, pure, Option.bind_eq_some_iff, provided_some,
  cases f <;> simp [WalkResult.page?]
  cases f <;> simp [WalkResult.table?]
  cases h with
  cases h with
  cases h with
  cases h with
  constructor
  constructor
  constructor
  simp only [Tlb.setDirty, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
  {acc : Access} {t t' : Tlb} {m : MemEvent} {e : Option MemEvent} {a : Translation}
  | .dirty _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
  | _ => constructor <;> assumption
  | earlier top v x a b c d e => exact .earlier top v (le x) a b c d e
  | extend => apply Tlb.Fill.extend <;> assumption
  | failEarly _ _ _ _ h a b c =>
  | fault _ _ _ _ h1 h2 h3 => exact .fault _ _ _ _ h1 h2 h3
  | fault w tb x cause h1 h2 h3 =>
  | hit _ _ h1 h2 h3 h4 h5 => exact .hit _ _ h1 h2 h3 h4 h5
  | hit w pg h1 h2 h0 h3 h4 =>
  | setAccessed => apply Tlb.Fill.setAccessed <;> assumption
  | setDirty _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 => exact .setDirty _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7
  | setDirty w _ tb pg x h1 h2 h3 h4 h5 h6 h7 =>
  | staleFailure _ _ h1 h2 h3 h4 => exact .staleFailure _ _ h1 h2 h3 h4
  | staleFailure w cause h1 h2 h3 h4 =>
  | stalePermissions _ _ h0 h1 h2 h3 h4 => exact .stalePermissions _ _ (le _ _ h0) h1 h2 h3 h4
  | stalePermissions w cause h0 h1 h2 h3 h4 =>
  | tableOutsideRam _ _ _ h1 h2 h3 => exact .tableOutsideRam _ _ _ h1 h2 h3
  | tableOutsideRam w tb other h1 h2 h3 =>
  | unpaged h => exact .unpaged h
  | unpaged h => exact ⟨0, .noWalk, by simp [Tlb.translate, provided_some, h]⟩
  · intro h
  · intro h
  · obtain ⟨h, rfl, rfl, rfl⟩ := h; exact .unpaged h
  · obtain ⟨w, hw, tb, h1, cause, h2, rfl, rfl, rfl⟩ := h
  · obtain ⟨w, hw, tb, h1, h2, rfl, rfl, rfl⟩ := h
  · obtain ⟨w, hw, tb, h1, pg, h2, ⟨⟨h3, h4⟩, h5⟩, rfl, rfl, rfl⟩ := h
  · obtain ⟨w, hw, y, h, rfl, rfl, rfl⟩ := h
  · rintro ⟨o, w, tb, pg, now, x, h0, h1, h2, h3, h4, hp, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨x, c, h⟩
  · rintro ⟨x, h⟩
  · rintro ⟨x, j, k, o, ho, pg, h2, w, hw, tb, h7, now, h9,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The rules of paging and interrupts: monotone in the profile, and equal to their interpreter. -/
@[expose] public section
end X86
module
namespace X86
public import X86.Exec.Paging
theorem Accept.mono {p q : Profile} {r a e b}
theorem accept_iff {p : Profile} {r : Regs} {a a' : Apic} {ev : Accepted} :
theorem provided_some {α : Type} {b : Bool} {a c : α} :
theorem Tlb.Fill.mono (le : p.Le q) (h : Tlb.Fill p cpu r t m t') : Tlb.Fill q cpu r t m t' := by
theorem Tlb.fill_iff : Tlb.Fill p cpu r t m t' ↔ ∃ x c, Tlb.fill p cpu r t x c = some (m, t') := by
theorem Tlb.mark_iff : Tlb.SetDirty p cpu r la acc t m t' ↔
theorem Tlb.SetDirty.mono (le : p.Le q) :
theorem Tlb.Translate.mono (le : p.Le q) (h : Tlb.Translate p cpu isRam r la acc t e a t') :
theorem Tlb.translate_complete (h : Tlb.Translate p cpu isRam r la acc t e a t') :
theorem Tlb.translate_sound {x : PageEntry} {c : TranslateOracle}
theorem WalkResult.page?_some {f : WalkResult} {x : Page} : f.page? = some x ↔ f = .page x := by
theorem WalkResult.table?_some {f : WalkResult} {x : PhysFrame} : f.table? =
variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {la : Bits 64}
