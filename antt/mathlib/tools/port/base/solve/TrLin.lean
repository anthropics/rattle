-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrRing
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Algebra.Order.Field.Basic
/-! Linear arithmetic over ordered rings and fields: a combination of the facts is sought by elimination, then checked. -/
set_option autoImplicit false
universe u

/-- Both facts, to be multiplied. By hand in base. -/
axiom TrBase.Times (p q : Prop) : Prop
axiom TrBase.Times.out {p q : Prop} (h : TrBase.Times p q) : p ∧ q
axiom TrBase.times {p q : Prop} (hp : p) (hq : q) : TrBase.Times p q

noncomputable section
namespace Solver
open Nf

inductive Fact where
  | le (a b : Expr) | lt (a b : Expr) | eq (a b : Expr) | and (p q : Fact) | times (p q : Fact) | no | yes

def Fact.says {α : Type u} [CommSemiring α] [LE α] [LT α] (X : More α) (ρ : List α) (σ : List Nat) (f : Fact) : Prop :=
  f.rec (fun a b => a.run X ρ σ ≤ b.run X ρ σ) (fun a b => a.run X ρ σ < b.run X ρ σ) (fun a b => a.run X ρ σ = b.run X ρ σ)
    (fun _ _ p q => p ∧ q) (fun _ _ p q => TrBase.Times p q) False True

/-- 0 = p, 0 ≤ p or 0 < p, by r = 0, 1, 2. -/
inductive Signs where
  | nil | cons (r : Nat) (p : Nf) (rest : Signs)
/-- Sums, each with the combination of the facts that gives it. -/
inductive Rows where
  | nil | cons (p k : Nf) (rest : Rows)

def gap (F : Flags) (a b : Expr) : Nf := (b.sub a).norm F
def Signs.append (s t : Signs) : Signs := s.rec t fun r p _ ih => .cons r p ih
def Signs.scale (F : Flags) (r : Nat) (p : Nf) (s t : Signs) : Signs :=
  s.rec t fun r' p' _ ih => .cons (pick (Nat.ble r r') r r') (mul F p p') ih
def Signs.mul (F : Flags) (s t : Signs) : Signs := s.rec .nil fun r p _ ih => Signs.scale F r p t ih
def Fact.signs (F : Flags) (f : Fact) : Signs :=
  f.rec (fun a b => .cons 1 (gap F a b) .nil) (fun a b => .cons 2 (gap F a b) .nil) (fun a b => .cons 0 (gap F a b) .nil)
    (fun _ _ s t => s.append t) (fun _ _ s t => Signs.mul F s t) (.cons 2 zero .nil) .nil
def Signs.sign (s : Signs) : Nat → Nat := s.rec (fun _ => 0) fun r _ _ ih i => i.rec r fun j _ => ih j
def Signs.sum (s : Signs) : Nat → Nf := s.rec (fun _ => zero) fun _ p _ ih i => i.rec p fun j _ => ih j

def index (m : Nf) : Nat := m.onVar (fun i => i) 0
/-- The sum of the facts by the coefficients k. -/
def total (F : Flags) (s : Signs) (k : Nf) : Nf :=
  k.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero)
    (fun c m _ _ ih => add F (scale F c one (s.sum (index m))) ih) (fun _ _ _ _ _ _ => zero)
/-- The sign of that sum: 1 or 2, or 0 if an inequality is taken negatively. -/
def strength (s : Signs) (k : Nf) : Nat :=
  k.rec 1 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
    (fun c m _ _ ih => pick (Nat.beq (s.sign (index m)) 0) ih (pick (both (Nat.beq c.n 0) (Nat.ble 1 ih))
      (pick (both (Nat.ble 2 (s.sign (index m))) (both (Nat.ble 1 c.p) (Nat.ble 1 c.d))) 2 ih) 0))
    (fun _ _ _ _ _ _ => 1)
def negative (t : Nf) : Bool :=
  t.onTerm (fun c m r => both (m.is 1) (both (r.is 0) (both (Nat.beq c.p 0) (both (Nat.ble 1 c.n) (Nat.ble 1 c.d))))) false
def absurdSum (r : Nat) (t : Nf) : Bool := pick (t.is 0) (Nat.ble 2 r) (both (Nat.ble 1 r) (negative t))
def check (F : Flags) (s : Signs) (k : Nf) : Bool := absurdSum (strength s k) (total F s k)

def coeff (m t : Nf) : Co :=
  t.rec (.of 0) (.of 0) (fun _ => .of 0) (fun _ => .of 0) (fun _ _ => .of 0)
    (fun c m' _ _ ih => byOrd (m.cmp m') ih c (.of 0)) (fun _ _ _ _ _ _ => .of 0)
def Signs.rows (s : Signs) : Nat → Rows := s.rec (fun _ => .nil) fun _ p _ ih i => .cons p (term (.of 1) (var i) zero) (ih (i + 1))
def Signs.size (s : Signs) : Nat := s.rec 0 fun _ _ _ ih => ih + 1
def cross (F : Flags) (a b : Co) (s t : Nf) : Nf := add F (scale F a one t) (scale F (b.mul .minus) one s)
def rid (F : Flags) (a : Co) (p k p' k' : Nf) (b : Co) (rest : Rows) : Rows :=
  pick b.isZero (.cons p' k' rest) (.cons (cross F a b p p') (cross F a b k k') rest)
def Rows.without (F : Flags) (a : Co) (m p k : Nf) (rows : Rows) : Rows :=
  rows.rec .nil fun p' k' _ ih => rid F a p k p' k' (coeff m p') ih
def tries (F : Flags) (s : Signs) (k : Nf) : Bool := pick (check F s k) true (check F s (neg F k))
def search (F : Flags) (s : Signs) (fuel : Nat) : Rows → Bool :=
  fuel.rec (fun _ => false) fun _ ih rows => rows.rec false fun p k rest _ =>
    p.onTerm (fun a m _ => pick (m.is 1) (pick (tries F s k) true (ih rest)) (ih (rest.without F a m p k)))
      (pick (tries F s k) true (ih rest))
def refutes (F : Flags) (s : Signs) : Bool := search F s s.size (s.rows 0)
def follows (F : Flags) (h g : Fact) : Bool :=
  g.rec (fun a b => refutes F (.cons 2 (gap F b a) (h.signs F))) (fun a b => refutes F (.cons 1 (gap F b a) (h.signs F)))
    (fun a b => both (refutes F (.cons 2 (gap F b a) (h.signs F))) (refutes F (.cons 2 (gap F a b) (h.signs F))))
    (fun _ _ p q => both p q) (fun _ _ _ _ => false) (refutes F (h.signs F)) true

variable {α : Type u} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {F : Flags} {M : Model α}
def Sign (r : Nat) (x : α) : Prop := (r = 0 → x = 0) ∧ 0 ≤ x ∧ (2 ≤ r → 0 < x)
def Signs.Hold (M : Model α) : Signs → Prop
  | .nil => True
  | .cons r p s => Sign r (M.val p) ∧ s.Hold M
structure Ordered (F : Flags) (M : Model α) : Prop where
  laws : Laws F M
  ring : F.ring = true
  μ : M.μ = -1
  nonneg : ∀ d, 0 ≤ M.ι d
  pos : ∀ d, 1 ≤ d → 0 < M.ι d

omit [IsStrictOrderedRing α] in
theorem hold_append {s t : Signs} (hs : s.Hold M) (ht : t.Hold M) : (s.append t).Hold M := by
  induction s with
  | nil => exact ht
  | cons r p s ih => exact ⟨hs.1, ih hs.2⟩
theorem sign_mul {r r' : Nat} {x y : α} (hx : Sign r x) (hy : Sign r' y) : Sign (pick (Nat.ble r r') r r') (x * y) := by
  refine pick_ind (Sign · _) (fun e => ?_) fun e => ?_
  · exact ⟨fun z => by rw [hx.1 z, zero_mul], mul_nonneg hx.2.1 hy.2.1,
      fun z => mul_pos (hx.2.2 z) (hy.2.2 (z.trans (Nat.le_of_ble_eq_true e)))⟩
  · have : r' ≤ r := (Nat.le_total r' r).resolve_right (fun l => by rw [Nat.ble_eq_true_of_le l] at e; exact nomatch e)
    exact ⟨fun z => by rw [hy.1 z, mul_zero], mul_nonneg hx.2.1 hy.2.1, fun z => mul_pos (hx.2.2 (z.trans this)) (hy.2.2 z)⟩
theorem hold_mul (h : Laws F M) {s t : Signs} (hs : s.Hold M) (ht : t.Hold M) : (Signs.mul F s t).Hold M := by
  induction s with
  | nil => trivial
  | cons r p s ih =>
    have k := ih hs.2
    show (Signs.scale F r p t (Signs.mul F s t)).Hold M
    generalize Signs.mul F s t = w at k
