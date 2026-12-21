-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrRing
/-! Equations in a field: what is known not to vanish is cleared from the denominators. -/
set_option autoImplicit false
universe u
noncomputable section
namespace Solver
open Nf

inductive Claim where
  | eq (a b : Expr) | ne (a b : Expr) | and (p q : Claim) | same (p q : Claim) | yes

def Claim.says {α : Type u} [CommSemiring α] (X : More α) (ρ : List α) (σ : List Nat) (f : Claim) : Prop :=
  f.rec (fun a b => a.run X ρ σ = b.run X ρ σ) (fun a b => ¬ a.run X ρ σ = b.run X ρ σ) (fun _ _ p q => p ∧ q) (fun _ _ p q => p = q) True

inductive Sums where
  | nil | cons (p : Nf) (rest : Sums)
def Sums.any (s : Sums) (f : Nf → Bool) : Bool := s.rec false fun p _ ih => pick (f p) true ih
def diff (F : Flags) (a b : Expr) : Nf := (a.sub b).norm F
/-- The sums that the claim makes zero, or that it keeps from zero, before those of s. -/
def Claim.zeros (F : Flags) (c : Claim) : Sums → Sums :=
  c.rec (fun a b s => .cons (diff F a b) s) (fun _ _ s => s) (fun _ _ p q s => p (q s)) (fun _ _ _ _ s => s) fun s => s
def Claim.units (F : Flags) (c : Claim) : Sums → Sums :=
  c.rec (fun _ _ s => s) (fun a b s => .cons (diff F a b) s) (fun _ _ p q s => p (q s)) (fun _ _ _ _ s => s) fun s => s

def lead (t : Nf) : Co := t.onTerm (fun c _ _ => c) (.of 0)
def Co.nonzero (F : Flags) (c : Co) : Bool :=
  pick c.isUnit true (both F.char0 (both (Nat.ble 1 c.d) (pick (Nat.beq c.n 0) (Nat.ble 1 c.p) (Nat.beq c.p 0))))
def asSum (b : Nf) : Nf := pick (b.is 5) b (atom b)
/-- t is a multiple of p. -/
def like (F : Flags) (t p : Nf) : Bool :=
  pick (same t p) true (both ((lead t).nonzero F) (same (scale F (lead t) one p) (scale F (lead p) one t)))
def knownM (f : Nf → Bool) (m : Nf) : Bool :=
  m.rec false true (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ _ => false)
    fun b _ _ _ _ ih => both (b.onInv f (f b)) ih
/-- t does not vanish: it is a multiple of a unit, or a term whose bases are. -/
def known (F : Flags) (us : Sums) (t : Nf) : Bool :=
  pick (us.any (like F t)) true (t.onTerm (fun c m r => both (r.is 0) (both (c.nonzero F)
    (knownM (fun b => pick (us.any (like F (asSum b))) true (b.onTerm (fun c m r => both (m.is 1) (both (r.is 0) (c.nonzero F))) false)) m))) false)

def expOf (y m : Nf) : Nf :=
  m.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero) (fun _ _ _ _ _ => zero) fun b e _ _ _ ih => pick (same b y) e ih
def without (y m : Nf) : Nf :=
  m.rec zero one var cast (fun s _ => inv s) (fun c m r _ _ => term c m r) fun b e r _ _ ih => pick (same b y) r (fac b e ih)
def signed : Flags := ⟨true, false, false⟩
def positive (t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero) (fun c m _ _ ih => pick (Nat.beq c.n 0) (term c m ih) ih) fun _ _ _ _ _ _ => zero
/-- What e lacks of k. -/
def lacks (k e : Nf) : Nf := positive (add signed k (neg signed e))
def most (y t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero)
    (fun _ m _ _ ih => add plain (expOf y m) (lacks ih (expOf y m))) fun _ _ _ _ _ _ => zero
def fills (y k t : Nf) : Bool :=
  t.rec true false (fun _ => false) (fun _ => false) (fun _ _ => false)
    (fun _ m _ _ ih => both (same (add plain (expOf y m) (lacks k (expOf y m))) k) ih) fun _ _ _ _ _ _ => false
/-- b ^ k times t, where y is the inverse of b. -/
def lift (F : Flags) (b y k t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero)
    (fun c m _ _ ih => add F (scale F c (without y m) (pow F b (lacks k (expOf y m)))) ih) fun _ _ _ _ _ _ => zero
def belowM (f : Nf → Bool) (d m : Nf) : Nf :=
  m.rec d d (fun _ => d) (fun _ => d) (fun _ _ => d) (fun _ _ _ _ _ => d) fun b _ _ _ _ ih => b.onInv (fun s => pick (f s) b ih) ih
/-- An inverse in t whose base passes f; else zero. -/
def below (f : Nf → Bool) (t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero) (fun _ m _ _ ih => belowM f ih m) fun _ _ _ _ _ _ => zero
def step (F : Flags) (f : Nf → Bool) (next : Nf → Nf) (t y : Nf) : Nf :=
  y.onInv (fun b => pick (both (f b) (fills y (most y t) t)) (next (lift F (asSum b) y (most y t) t)) t) t
def passes (F : Flags) (us : Sums) (ih : Nf → Nf) (b : Nf) : Bool := pick (known F us (asSum b)) true (both (b.is 5) (known F us (ih b)))
/-- A multiple of t by a unit, with no unit left in a denominator. -/
def clear (F : Flags) (us : Sums) (fuel : Nat) : Nf → Nf :=
  fuel.rec (fun t => t) fun _ ih t => step F (passes F us ih) ih t (below (passes F us ih) t)

/-! A quotient is guessed by long division, and checked. -/
def dividesM (m m' : Nf) : Bool :=
  m.rec false true (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ _ => false)
    fun b e _ _ _ ih => both ((lacks e (expOf b m')).is 0) ih
def lessM (b e m : Nf) : Nf := pick (e.is 0) m (mulM (fac b e one) m)
def overM (m : Nf) : Nf → Nf :=
  m.rec (fun x => x) (fun x => x) (fun _ x => x) (fun _ x => x) (fun _ _ x => x) (fun _ _ _ _ _ x => x)
    fun b e _ _ _ ih x => ih (lessM b (lacks (expOf b x) e) (without b x))
def first (F : Flags) (c m c' m' : Nf) (next : Nf → Nf) (t p : Nf) : Nf :=
  add F (scale F ((lead c').mul (lead c).inv) (overM m m') unit) (next (add F t (scale F (((lead c').mul (lead c).inv).mul .minus) (overM m m') p)))
def quotient (F : Flags) (p : Nf) (fuel : Nat) : Nf → Nf :=
  fuel.rec (fun _ => zero) fun _ ih t => t.onTerm (fun _ m' _ => p.onTerm (fun _ m _ => pick (dividesM m m') (first F p m t m' ih t p) zero) zero) zero
def multiple (F : Flags) (t p : Nf) : Bool := same (mul F (quotient F p 200 t) p) t
def stripOne (F : Flags) (t p : Nf) : Nf := pick (both (p.onTerm (fun _ m _ => (m.is 1).rec true false) false) (multiple F t p)) (quotient F p 200 t) t
def strip (F : Flags) (us : Sums) : Nf → Nf := us.rec (fun t => t) fun p _ ih t => ih (stripOne F (stripOne F t p) p)
def follows' (F : Flags) (t p : Nf) : Bool := pick (same t p) true (pick (same t (neg F p)) true (multiple F t p))
/-- What is left of t once the multiples of p's first term are taken out. -/
def remainder (F : Flags) (p : Nf) (fuel : Nat) : Nf → Nf :=
  fuel.rec (fun t => t) fun _ ih t => t.onTerm (fun c' m' r => p.onTerm (fun c m _ => pick (both (dividesM m m') (c.nonzero F))
    (ih (add F t (scale F ((c'.mul c.inv).mul .minus) (overM m m') p))) (term c' m' (ih r))) t) t
def reduce (F : Flags) (zs : Sums) : Nf → Nf := zs.rec (fun t => t) fun p _ ih t => ih (remainder F p 300 t)
def reduced (F : Flags) (f : Nf → Nf) (zs : Sums) : Sums := zs.rec .nil fun p _ ih => .cons (reduce F ih (reduce F ih (f p))) ih
def reduces (F : Flags) (zs : Sums) (t : Nf) : Bool := (reduce F zs (reduce F zs (reduce F zs t))).is 0
def vanishes (F : Flags) (us zs : Sums) (t : Nf) : Bool :=
  pick (pick (t.is 0) true (reduces F (reduced F (fun z => strip F us (clear F us 30 z)) zs) t)) true (zs.any fun z => pick (follows' F t (clear F us 30 z)) true (follows' F t (strip F us (clear F us 30 z))))
def entails (F : Flags) (g : Claim) : Claim → Bool :=
  g.rec (fun a b h => vanishes F (h.units F .nil) (h.zeros F .nil) (clear F (h.units F .nil) 30 (diff F a b)))
    (fun a b h => known F (h.units F .nil) (clear F (h.units F .nil) 30 (diff F a b)))
    (fun _ _ p q h => both (p h) (q h)) (fun p q x y h => both (y (.and p h)) (x (.and q h))) fun _ => true
def settles (F : Flags) (h g : Claim) : Bool := entails F g h

def ensues (F : Flags) (h g : Claim) : Bool :=
  g.rec (fun a b => reduces F (reduced F (fun z => z) (h.zeros F .nil)) (diff F a b)) (fun _ _ => false) (fun _ _ p q => both p q) (fun _ _ _ _ => false) true

def Sums.All (s : Sums) (P : Nf → Prop) : Prop := s.rec True fun p _ ih => P p ∧ ih
section
variable {α : Type u} [CommSemiring α] {F : Flags} {M : Model α}
theorem val_remainder (h : Laws F M) {p : Nf} (z : M.val p = 0) (fuel : Nat) (t : Nf) : M.val (remainder F p fuel t) = M.val t := by
  induction fuel generalizing t with
  | zero => rfl
  | succ n ih => cases t with
    | term c' m' r => cases p with
      | term c m s =>
        exact pick_ind (M.val · = _) (fun _ => (ih _).trans (by rw [val_add h, val_scale h, z, mul_zero, add_zero])) fun _ => congrArg (_ + ·) (ih r)
      | _ => rfl
    | _ => rfl
theorem val_reduce (h : Laws F M) {zs : Sums} (z : zs.All (M.val · = 0)) (t : Nf) : M.val (reduce F zs t) = M.val t := by
  induction zs generalizing t with
  | nil => rfl
  | cons p s ih => exact (ih z.2 _).trans (val_remainder h z.1 _ t)
theorem reduced_zero (h : Laws F M) {f : Nf → Nf} (hf : ∀ p, M.val p = 0 → M.val (f p) = 0) {zs : Sums} (z : zs.All (M.val · = 0)) :
    (reduced F f zs).All (M.val · = 0) := by
  induction zs with
  | nil => trivial
  | cons p s ih => exact ⟨(val_reduce h (ih z.2) _).trans ((val_reduce h (ih z.2) _).trans (hf p z.1)), ih z.2⟩
theorem reduces_zero (h : Laws F M) {zs : Sums} (z : zs.All (M.val · = 0)) {t : Nf} (e : reduces F zs t = true) : M.val t = 0 := by
  rw [← val_reduce h z t, ← val_reduce h z (reduce F zs t), ← val_reduce h z (reduce F zs _), is_zero e]; rfl
end

variable {α : Type u} [Field α] {F : Flags} {M : Model α}
structure InField (F : Flags) (M : Model α) : Prop where
  laws : Laws F M
  μ : M.μ = -1
  inv : ∀ a, M.inv a = a⁻¹
theorem any_true {s : Sums} {P : Nf → Prop} {f : Nf → Bool} (hs : s.All P) (h : s.any f = true) : ∃ p, P p ∧ f p = true := by
  induction s with
  | nil => exact nomatch h
  | cons p s ih =>
    revert h
    exact pick_ind (fun b => b = true → _) (fun e _ => ⟨p, hs.1, e⟩) fun _ e => ih hs.2 e
theorem or_true {a b : Bool} (h : pick a true b = true) : a = true ∨ b = true := by cases a; exact .inr h; exact .inl rfl
theorem co_ne (o : InField F M) {c : Co} (h : c.nonzero F = true) : M.co c ≠ 0 := by
  obtain ⟨p, n, d⟩ := c
  rcases or_true h with h | h
  · have e := both_true h
    have e1 : p + n = 1 := (TrBase.Fast.add_eq p n).trans (Nat.eq_of_beq_eq_true e.1)
    cases (Nat.eq_of_beq_eq_true e.2 : d = 1)
    have : p = 1 ∧ n = 0 ∨ p = 0 ∧ n = 1 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [co_mk, o.laws.ι_one, o.μ]
  · have h := both_true h; have k := both_true h.2
    have c := o.laws.cancel h.1
    have hd : M.ι d ≠ 0 := right_ne_zero_of_mul_eq_one (c d (Nat.ne_of_gt (Nat.le_of_ble_eq_true k.1)))
    have hn : ∀ n : Nat, n ≠ 0 → (n : α) ≠ 0 := fun n l => left_ne_zero_of_mul_eq_one (c n l)
    have l := k.2
    revert l
    refine pick_ind (fun b => b = true → _) (fun e l => ?_) fun e l => ?_
    · cases (Nat.eq_of_beq_eq_true e : n = 0)
      simpa [co_mk, hd] using hn p (Nat.ne_of_gt (Nat.le_of_ble_eq_true l))
    · cases (Nat.eq_of_beq_eq_true l : p = 0)
      simpa [co_mk, hd, o.μ] using hn n (Nat.ne_of_beq_eq_false e)
