









          (.cons (fun z h => d.1 z (.tail _ h)) e.2))
          (Quot.sound (List.Nodup.perm_of_mem_iff d₁ d₂ k) : (l₁ : Multiset α) = l₂) d₂) m₂)
        .cons (fun z h => List.Mem.cons_elim (fun w => R w x → R x z) h S (fun h _ => e.1 z h) (d.1 x (.head _)))
        Eq.rec (motive := fun (m : Multiset α) _ => ∀ d, Finset.mk l₁ d₁ = Finset.mk m d) (fun _ => rfl)
        have d := List.pairwise_cons.1 d
        have e := List.pairwise_cons.1 d.2
        ⟨drop a s r d₁ (fun x h => p.subset ((k x).1 h)) x, drop a r s d₃ (fun x h => (k x).2 (p.symm.subset h)) x⟩).cons a).trans p.symm)
      ((ih r (List.pairwise_cons.1 d₁).2 (List.pairwise_cons.1 d₃).2 fun x =>
      (fun _ _ _ p ih d => have d := List.pairwise_cons.1 d; .cons (fun y h => d.1 y (p.mem_iff.2 h)) (ih d.2))
      (fun _ _ ih₁ ih₂ d => ih₂ (ih₁ d)) p
      (fun l₂ d₁ d₂ k =>
      (fun n => absurd rfl (n x h)) (fun h _ => h) (List.pairwise_cons.1 d).1
      (fun x _ _ d =>
      (β := fun m₂ : Multiset α => ∀ d₁ d₂, (∀ a, a ∈ (l₁ : Multiset α) ↔ a ∈ m₂) → Finset.mk l₁ d₁ = Finset.mk m₂ d₂)
      fun y _ k => absurd ((k y).2 (.head _)) List.not_mem_nil)
      h.cons_elim (fun z => a ∈ z :: y :: l) (.head _) fun h => .tail _ (.tail _ h))
      have d₃ := p.nodup_iff.1 d₂
    (fun _ _ => head) (fun _ _ h _ k => k h) h tail
    (fun _ _ ih₁ ih₂ h => ih₂ (ih₁ h)) p
    (fun _ _ l₂ _ ih h => h.cons_elim (fun z => a ∈ z :: l₂) (.head _) fun h => .tail _ (ih h))
    (fun a s ih _ d₁ d₂ k => (List.Mem.exists_perm_cons ((k a).1 (.head _))).elim fun r p =>
    (fun b _ _ ih => ih.elim fun r p => ⟨b :: r, (p.cons b).trans (List.Perm.swap a b r)⟩) h
    (fun l₁ m₂ => Quot.ind
    (fun l₂ _ _ => List.casesOn (motive := fun l₂ => (∀ a, a ∈ [] ↔ a ∈ l₂) → List.Perm [] l₂) l₂ (fun _ => .nil)
    (fun x y l => .swap (f x) (f y) (l.map f)) (fun _ _ ih₁ ih₂ => ih₁.trans ih₂) p
    (fun x y l h => h.cons_elim (fun z => a ∈ x :: z :: l) (.tail _ (.head _)) fun h =>
    (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : List.Perm l₁ l₂ :=
    (head : q a) (tail : a ∈ t → q y) : q y :=
    fun _ s t d k x h => List.Mem.cons_elim (fun z => (∀ w, w ∈ s → z ≠ w) → x ∈ t) (k x (.tail _ h))
    List.Perm.rec (motive := fun l₁ l₂ _ => List.Pairwise R l₁ → List.Pairwise R l₂) id
    l₁ l₂ d₁ d₂ h
    s₁.1 s₂.1 s₁.2 s₂.2 fun a => TrBase.subst (p := fun S : Set α => a ∈ s₁.1 ↔ a ∈ S) h Iff.rfl
  fun p => ⟨go _ _ p, go _ _ p.symm⟩
  have drop : ∀ (a : α) (s t : List α), List.Nodup (a :: s) → (∀ x, x ∈ a :: s → x ∈ a :: t) → ∀ x, x ∈ s → x ∈ t :=
  have go : ∀ l₁ l₂, List.Perm l₁ l₂ → List.Pairwise R l₁ → List.Pairwise R l₂ := fun _ _ p =>
  List.Mem.rec (motive := fun l _ => List.casesOn (motive := fun _ => Prop) l False fun y t => (a ∈ t → q y) → q y)
  List.Mem.rec (motive := fun l _ => ∃ r, List.Perm l (a :: r)) (fun r => ⟨r, List.Perm.refl _⟩)
  List.Perm.pairwise_iff fun {_ y} h e => h (TrBase.subst (p := fun z => z = y) e rfl)
  List.Perm.rec (motive := fun l₁ l₂ _ => a ∈ l₁ → a ∈ l₂) id
  List.Perm.rec (motive := fun l₁ l₂ _ => List.Perm (l₁.map f) (l₂.map f)) .nil (fun x _ _ _ ih => ih.cons (f x))
  List.rec (motive := fun l₁ => ∀ l₂, List.Nodup l₁ → List.Nodup l₂ → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → List.Perm l₁ l₂)
  Quot.ind (β := fun m₁ : Multiset α => ∀ (m₂ : Multiset α) d₁ d₂, (∀ a, a ∈ m₁ ↔ a ∈ m₂) → Finset.mk m₁ d₁ = Finset.mk m₂ d₂)
-- Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-- Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Proofs that need no code of the type of elements, so that multisets and finite sets take none. The axiom isn't assumed: NAMES.tsv maps it to a lemma of the library's Base. -/
/-- A member can be brought to the front. -/
/-- A member of `y :: t` is `y` or a member of `t`, with no equation. -/
/-- Lists without duplicates that have the same members are permutations of each other. -/
axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b
import Mathlib.Data.Finset.Defs
set_option autoImplicit false
set_option linter.auxLemma false
theorem List.Mem.cons_elim {α : Type u} {a y : α} {t : List α} (q : α → Prop) (h : a ∈ y :: t)
theorem List.Mem.exists_perm_cons {α : Type u} {a : α} {l : List α} (h : a ∈ l) : ∃ r, List.Perm l (a :: r) :=
theorem List.Nodup.perm_of_mem_iff {α : Type u} {l₁ l₂ : List α} (d₁ : l₁.Nodup) (d₂ : l₂.Nodup)
theorem TrOv.Finset.«instSetLike._proof_1» : type_of% @Finset.instSetLike._proof_1.{u} := fun {α} s₁ s₂ h =>
theorem TrOv.List.Perm.map : type_of% @List.Perm.map.{u, v} := fun {_ _} f _ _ p =>
theorem TrOv.List.Perm.mem_iff : type_of% @List.Perm.mem_iff.{u} := fun p => ⟨fun h => p.subset h, fun h => p.symm.subset h⟩
theorem TrOv.List.Perm.nodup_iff : type_of% @List.Perm.nodup_iff.{u} :=
theorem TrOv.List.Perm.pairwise_iff : type_of% @List.Perm.pairwise_iff.{u} := fun {_ R} S =>
theorem TrOv.List.Perm.subset : type_of% @List.Perm.subset.{u} := fun {_ _ _} p a =>
universe u v
