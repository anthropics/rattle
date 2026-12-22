













                                        exact h⟩
      by_cases c : k = r + 1
      exact ⟨u, b, by omega, e⟩
      exact ⟨v, by omega, by rw [e]; exact Nat.succ_le_succ b⟩
      intro t r a x e
      obtain ⟨_ | ⟨x, p⟩, v, h⟩ := reach 0 s
      obtain ⟨q, v', h'⟩ := reach (r + 1) (last s (y.1 :: y.2))
      obtain ⟨u, a, b⟩ := ih
      obtain ⟨u, b, h, e⟩ := ih (t + 1) r _ y (by rw [succ, e])
      obtain ⟨v, _, c, e⟩ := fresh _ u _ _ _ rfl
      obtain ⟨y, v, h⟩ := ih
      refine (hits_append (p := y.1 :: y.2)).2 ?_
      refine ⟨(y.1, y.2 ++ q), (valid_append G (p := y.1 :: y.2)).2 ⟨v, v'⟩, fun k e => ?_⟩
      rintro t r a x e (h | h)
      rw [succ]; revert ih; rcases X t with ⟨_, _, _, _ | _⟩ <;> intro ih
      Valid G s (y.1 :: y.2) ∧ ∀ k, k ≤ r → Hits (O k) s (y.1 :: y.2) := by
      · cases h
      · exact (hP (_, _)).1
      · exact (ih (t + 1) r _ y (by rw [succ, e]) h).imp fun u v => ⟨by omega, v.2⟩
      · exact .inl (h k (by omega))
      · exact .inr (c ▸ h')
      · exact ih.2
      · exact ⟨(x, p), v, fun k e => by obtain rfl : k = 0 := by omega
      · exact ⟨t, Nat.le_refl _, e ▸ h⟩
      ∀ k t, ∃ u, t ≤ u ∧ O k (st u) (lb u) (st (u + 1)) := by
      ∃ u, t ≤ u ∧ O k (X u).2.1 (X u).2.2.1.1 (X u).2.2.1.2 := by
    Hits O s (p ++ q) ↔ Hits O s p ∨ Hits O (last s p) q := by
    induction k with
    induction p with
    induction p with
    induction r with
    induction t with
    intro k p
    intro k t
    intro p
    intro r s
    intro t
    intro t; rw [succ]; rcases X t with ⟨_, _, _, _ | _⟩ <;> rfl
    Reach G O' s := by
    | (r, _, x, []) => (r + 1, x.2, P (r, x.2))
    | (r, _, x, y :: p) => (r, x.2, y, p)
    | cons y p ih =>
    | cons y p ih =>
    | nil => exact fun t r a x e => ⟨t + 1, _, by omega, by rw [succ, e]⟩
    | nil => rintro t r a x e (h | ⟨⟨⟩⟩); exact ⟨t, Nat.le_refl _, e ▸ h⟩
    | succ k ih =>
    | succ r ih =>
    | succ t ih =>
    | zero =>
    | zero => exact (hP (0, s)).1
    | zero => exact ⟨t, Nat.le_refl _, Nat.zero_le _⟩
    ∃ (st : Nat → σ) (lb : Nat → L), st 0 = s ∧ (∀ t, G (st t) (lb t) (st (t + 1))) ∧
  clear v
  exact ⟨w, by omega, by simpa only [src] using h⟩
  have far : ∀ k t, ∃ u, t ≤ u ∧ k ≤ (X u).1 := by
  have fresh : ∀ p t r a x, X t = (r, a, x, p) → ∃ u b, t ≤ u ∧ X u = (r + 1, b, P (r, b)) := by
  have hit : ∀ k p t r a x, X t = (r, a, x, p) → Hits (O k) a (x :: p) →
  have round : ∀ r s, ∃ y : (L × σ) × List (L × σ),
  have src : ∀ t, (X (t + 1)).2.1 = (X t).2.2.1.2 := by
  have succ : ∀ t, X (t + 1) = next (X t) := fun _ => rfl
  have valid : ∀ t, Valid G (X t).2.1 ((X t).2.2.1 :: (X t).2.2.2) := by
  induction p generalizing s <;> simp_all [Hits, last, or_assoc]
  induction p generalizing s <;> simp_all [Valid, last, and_assoc]
  induction p generalizing s with
  let next : Nat × σ × (L × σ) × List (L × σ) → Nat × σ × (L × σ) × List (L × σ)
  let X : Nat → Nat × σ × (L × σ) × List (L × σ) := fun t => Nat.repeat next t (0, s, P (0, s))
  let ⟨p, v, h⟩ := r; ⟨(l, t) :: p, ⟨g, v⟩, .inr h⟩
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun x : Nat × σ => round x.1 x.2
  obtain ⟨p, v, x⟩ := r
  obtain ⟨u, a, b⟩ := far k t
  obtain ⟨v, c, d, e⟩ := fresh _ u _ _ _ rfl
  obtain ⟨w, f, h⟩ := hit k _ v _ _ _ e ((hP (_, c)).2 k b)
  refine ⟨fun t => (X t).2.1, fun t => (X t).2.2.1.1, rfl, fun t => by simpa only [src] using (valid t).1, fun k t => ?_⟩
  refine ⟨p, v, ?_⟩
  | _, [] => False
  | _, [] => True
  | cons _ _ ih => exact x.imp (h _ _ _) ih
  | nil => exact x
  | s, x :: p => G s x.1 x.2 ∧ Valid x.2 p
  | s, x :: p => O s x.1 x.2 ∨ Hits O x.2 p
  ⟨[(l, t)], ⟨g, trivial⟩, .inl o⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A run that meets countably many obligations infinitely often. -/
@[expose] public section
def Hits (O : σ → L → σ → Prop) : σ → List (L × σ) → Prop
def last (s : σ) (p : List (L × σ)) : σ := p.foldl (fun _ x => x.2) s
def Reach (O : σ → L → σ → Prop) (s : σ) : Prop := ∃ p, Valid G s p ∧ Hits O s p
def Valid : σ → List (L × σ) → Prop
end X86.Schedule
module
namespace X86.Schedule
public import X86.Machine.Fair
theorem exists_run (O : Nat → σ → L → σ → Prop) (reach : ∀ k s, Reach G (O k) s) (s : σ) :
theorem hits_append {O : σ → L → σ → Prop} {s p q} :
theorem Reach.later {O : σ → L → σ → Prop} {s l t} (g : G s l t) (r : Reach G O t) : Reach G O s :=
theorem Reach.mono {O O' : σ → L → σ → Prop} {s} (r : Reach G O s) (h : ∀ s l t, O s l t → O' s l t) :
theorem Reach.now {O : σ → L → σ → Prop} {s l t} (g : G s l t) (o : O s l t) : Reach G O s :=
theorem valid_append {s p q} : Valid G s (p ++ q) ↔ Valid G s p ∧ Valid G (last s p) q := by
variable {G}
variable {σ L : Type} (G : σ → L → σ → Prop)
