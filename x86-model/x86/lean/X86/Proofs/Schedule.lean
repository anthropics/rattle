-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Fair

/-! A run that meets countably many obligations infinitely often. -/

@[expose] public section
namespace X86.Schedule
variable {σ L : Type} (G : σ → L → σ → Prop)

def Valid : σ → List (L × σ) → Prop
  | _, [] => True
  | s, x :: p => G s x.1 x.2 ∧ Valid x.2 p

def Hits (O : σ → L → σ → Prop) : σ → List (L × σ) → Prop
  | _, [] => False
  | s, x :: p => O s x.1 x.2 ∨ Hits O x.2 p

def last (s : σ) (p : List (L × σ)) : σ := p.foldl (fun _ x => x.2) s

theorem valid_append {s p q} : Valid G s (p ++ q) ↔ Valid G s p ∧ Valid G (last s p) q := by
  induction p generalizing s <;> simp_all [Valid, last, and_assoc]

theorem hits_append {O : σ → L → σ → Prop} {s p q} :
    Hits O s (p ++ q) ↔ Hits O s p ∨ Hits O (last s p) q := by
  induction p generalizing s <;> simp_all [Hits, last, or_assoc]

def Reach (O : σ → L → σ → Prop) (s : σ) : Prop := ∃ p, Valid G s p ∧ Hits O s p

variable {G}
theorem Reach.now {O : σ → L → σ → Prop} {s l t} (g : G s l t) (o : O s l t) : Reach G O s :=
  ⟨[(l, t)], ⟨g, trivial⟩, .inl o⟩

theorem Reach.later {O : σ → L → σ → Prop} {s l t} (g : G s l t) (r : Reach G O t) : Reach G O s :=
  let ⟨p, v, h⟩ := r; ⟨(l, t) :: p, ⟨g, v⟩, .inr h⟩

theorem Reach.mono {O O' : σ → L → σ → Prop} {s} (r : Reach G O s) (h : ∀ s l t, O s l t → O' s l t) :
    Reach G O' s := by
  obtain ⟨p, v, x⟩ := r
  refine ⟨p, v, ?_⟩
  clear v
  induction p generalizing s with
  | nil => exact x
  | cons _ _ ih => exact x.imp (h _ _ _) ih

theorem exists_run (O : Nat → σ → L → σ → Prop) (reach : ∀ k s, Reach G (O k) s) (s : σ) :
    ∃ (st : Nat → σ) (lb : Nat → L), st 0 = s ∧ (∀ t, G (st t) (lb t) (st (t + 1))) ∧
      ∀ k t, ∃ u, t ≤ u ∧ O k (st u) (lb u) (st (u + 1)) := by
  have round : ∀ r s, ∃ y : (L × σ) × List (L × σ),
      Valid G s (y.1 :: y.2) ∧ ∀ k, k ≤ r → Hits (O k) s (y.1 :: y.2) := by
    intro r s
    induction r with
    | zero =>
      obtain ⟨_ | ⟨x, p⟩, v, h⟩ := reach 0 s
      · cases h
      · exact ⟨(x, p), v, fun k e => by obtain rfl : k = 0 := by omega
