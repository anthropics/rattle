-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.Paging

/-! The rules of paging and interrupts: monotone in the profile, and equal to their interpreter. -/

@[expose] public section
namespace X86

theorem provided_some {α : Type} {b : Bool} {a c : α} :
    guardThen b a = some c ↔ b = true ∧ a = c := by
  cases b <;> simp [guardThen]

theorem WalkResult.table?_some {f : WalkResult} {x : PhysFrame} : f.table? =
    some x ↔ f = .table x := by
  cases f <;> simp [WalkResult.table?]

theorem WalkResult.page?_some {f : WalkResult} {x : Page} : f.page? = some x ↔ f = .page x := by
  cases f <;> simp [WalkResult.page?]

variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {la : Bits 64}
  {acc : Access} {t t' : Tlb} {m : MemEvent} {e : Option MemEvent} {a : Translation}

theorem Tlb.Fill.mono (le : p.Le q) (h : Tlb.Fill p cpu r t m t') : Tlb.Fill q cpu r t m t' := by
  cases h with
  | extend => apply Tlb.Fill.extend <;> assumption
  | setAccessed => apply Tlb.Fill.setAccessed <;> assumption
  | failEarly _ _ _ _ h a b c =>
    exact .failEarly _ _ _ _
      (Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_left (le _ _))) a b c

theorem Tlb.Translate.mono (le : p.Le q) (h : Tlb.Translate p cpu isRam r la acc t e a t') :
    Tlb.Translate q cpu isRam r la acc t e a t' := by
  cases h with
  | unpaged h => exact .unpaged h
  | tableOutsideRam _ _ _ h1 h2 h3 => exact .tableOutsideRam _ _ _ h1 h2 h3
  | hit _ _ h1 h2 h3 h4 h5 => exact .hit _ _ h1 h2 h3 h4 h5
  | setDirty _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 => exact .setDirty _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7
  | fault _ _ _ _ h1 h2 h3 => exact .fault _ _ _ _ h1 h2 h3
  | stalePermissions _ _ h0 h1 h2 h3 h4 => exact .stalePermissions _ _ (le _ _ h0) h1 h2 h3 h4
  | staleFailure _ _ h1 h2 h3 h4 => exact .staleFailure _ _ h1 h2 h3 h4

theorem Tlb.SetDirty.mono (le : p.Le q) :
    Tlb.SetDirty p cpu r la acc t m t' → Tlb.SetDirty q cpu r la acc t m t'
  | .dirty _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    .dirty _ _ _ _ _ _ (le _ _ h0) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

theorem Tlb.fill_iff : Tlb.Fill p cpu r t m t' ↔ ∃ x c, Tlb.fill p cpu r t x c = some (m, t') := by
  constructor
  · intro h
    cases h with
    | extend w tb la x h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨x, .extend k la, by simp [Tlb.fill, provided_some, WalkResult.table?, *]⟩
    | setAccessed w tb la x h1 h2 h3 h4 h5 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨x, .setAccessed k la, by simp [Tlb.fill, provided_some, WalkResult.table?, *]⟩
    | failEarly w tb la x h0 h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨x, .extend k la, by simp only [Tlb.fill, bind, hk, Option.bind_some, h0, h2, h3]; rfl⟩
  · rintro ⟨x, c, h⟩
    cases c <;> simp only [Tlb.fill, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      WalkResult.table?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
    · obtain ⟨w, hw, tb, h1, h2, rfl, rfl⟩ := h
      cases hf : (w.next cpu r _ x).failed
      · exact .extend _ _ _ _ (List.mem_of_getElem? hw) h1 hf
      · exact .failEarly _ _ _ _ (by simpa [hf] using h2) (List.mem_of_getElem? hw) h1 hf
    · obtain ⟨w, hw, tb, h1, ⟨⟨h2, h3⟩, h4⟩, rfl, rfl⟩ := h
      exact .setAccessed _ _ _ _ (List.mem_of_getElem? hw) h1 h2 h3 h4

theorem Tlb.translate_sound {x : PageEntry} {c : TranslateOracle}
    (h : Tlb.translate p cpu isRam r la acc t x c = some (e, a, t')) :
    Tlb.Translate p cpu isRam r la acc t e a t' := by
  cases c <;> simp only [Tlb.translate, bind, pure, Option.bind_eq_some_iff, provided_some,
    Prod.mk.injEq, Option.some.injEq, WalkResult.table?_some, WalkResult.page?_some,
    Bool.and_eq_true,
    Bool.not_eq_true'] at h
  · obtain ⟨h, rfl, rfl, rfl⟩ := h; exact .unpaged h
  · obtain ⟨w, hw, y, h, rfl, rfl, rfl⟩ := h
    have hw := List.mem_of_getElem? hw
    unfold Tlb.consult at h
    split at h <;> simp only [provided_some, Bool.and_eq_true, Bool.not_eq_true', reduceCtorEq] at h
    · obtain ⟨h, rfl⟩ := h
      cases hf : w.failed
      · simp only [hf, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
        exact .stalePermissions _ _ h.1 hw hf h.2 ‹_›
      · exact .staleFailure _ _ hw hf (by simpa [hf] using h) ‹_›
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, rfl⟩ := h; exact .hit _ _ hw ‹_› h0 h1 h2
    · obtain ⟨h, rfl⟩ := h; exact .tableOutsideRam _ _ _ hw ‹_› h
  · obtain ⟨w, hw, tb, h1, pg, h2, ⟨⟨h3, h4⟩, h5⟩, rfl, rfl, rfl⟩ := h
    exact .setDirty _ _ _ _ _ (List.mem_of_getElem? hw) h1 h3 h4 rfl h2 h5
  · obtain ⟨w, hw, tb, h1, cause, h2, rfl, rfl, rfl⟩ := h
