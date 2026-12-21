-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-- Modified by Anthropic, 2026-12-13
import Mathlib.Data.Finset.Defs
/-! Proofs that need no code of the type of elements, so that multisets and finite sets take none. The axiom isn't assumed: NAMES.tsv maps it to a lemma of the library's Base. -/
set_option autoImplicit false
set_option linter.auxLemma false
universe u v

axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b

/-- A member of `y :: t` is `y` or a member of `t`, with no equation. -/
theorem List.Mem.cons_elim {α : Type u} {a y : α} {t : List α} (q : α → Prop) (h : a ∈ y :: t)
    (head : q a) (tail : a ∈ t → q y) : q y :=
  List.Mem.rec (motive := fun l _ => List.casesOn (motive := fun _ => Prop) l False fun y t => (a ∈ t → q y) → q y)
    (fun _ _ => head) (fun _ _ h _ k => k h) h tail

/-- A member can be brought to the front. -/
theorem List.Mem.exists_perm_cons {α : Type u} {a : α} {l : List α} (h : a ∈ l) : ∃ r, List.Perm l (a :: r) :=
  List.Mem.rec (motive := fun l _ => ∃ r, List.Perm l (a :: r)) (fun r => ⟨r, List.Perm.refl _⟩)
    (fun b _ _ ih => ih.elim fun r p => ⟨b :: r, (p.cons b).trans (List.Perm.swap a b r)⟩) h

theorem TrOv.List.Perm.subset : type_of% @List.Perm.subset.{u} := fun {_ _ _} p a =>
  List.Perm.rec (motive := fun l₁ l₂ _ => a ∈ l₁ → a ∈ l₂) id
    (fun _ _ l₂ _ ih h => h.cons_elim (fun z => a ∈ z :: l₂) (.head _) fun h => .tail _ (ih h))
    (fun x y l h => h.cons_elim (fun z => a ∈ x :: z :: l) (.tail _ (.head _)) fun h =>
      h.cons_elim (fun z => a ∈ z :: y :: l) (.head _) fun h => .tail _ (.tail _ h))
    (fun _ _ ih₁ ih₂ h => ih₂ (ih₁ h)) p

theorem TrOv.List.Perm.mem_iff : type_of% @List.Perm.mem_iff.{u} := fun p => ⟨fun h => p.subset h, fun h => p.symm.subset h⟩

theorem TrOv.List.Perm.pairwise_iff : type_of% @List.Perm.pairwise_iff.{u} := fun {_ R} S =>
  have go : ∀ l₁ l₂, List.Perm l₁ l₂ → List.Pairwise R l₁ → List.Pairwise R l₂ := fun _ _ p =>
    List.Perm.rec (motive := fun l₁ l₂ _ => List.Pairwise R l₁ → List.Pairwise R l₂) id
      (fun _ _ _ p ih d => have d := List.pairwise_cons.1 d; .cons (fun y h => d.1 y (p.mem_iff.2 h)) (ih d.2))
