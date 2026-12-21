







        fun x => (put_says (b := .no) ⟨False.elim, x⟩ f).1 (ih _ (both_true h).2)
      (by_says _ (fun x => ⟨fun _ => .inr x, fun _ => trivial⟩) (fun x => ⟨.inl, fun y => y.resolve_right x⟩) Iff.rfl)) (or_congr h k)
      (by_says _ (fun x => ⟨fun _ _ => x, fun _ => trivial⟩) (fun x => ⟨fun y z => (y z).elim, fun y z => x (y z)⟩) Iff.rfl)) (imp_congr h k)
      (by_says _ (fun x => ⟨fun y => ⟨y, x⟩, And.left⟩) (fun x => ⟨False.elim, fun y => x y.2⟩) Iff.rfl)) (and_congr h k)
      (Classical.em (nth True ρ f.first)).elim (fun x => (put_says (b := .yes) ⟨fun _ => x, fun _ => trivial⟩ f).1 (ih _ (both_true h).1))
      (fun h => (not_says p).trans ⟨fun k => ⟨fun x => (k x).elim, fun x => (h x).elim⟩, fun k x => h (k.1 x)⟩) Iff.rfl)
    (by_says q (fun h => ⟨fun k => ⟨fun _ => h, fun _ => k⟩, fun k => k.2 h⟩)
    (f.by y n d).says ρ σ ↔ P := by
    (fun _ _ p q => p ↔ q) fun _ _ p q => p = q
    (fun _ _ p q => p.alike q) fun _ _ p q => p.alike q
    (fun _ _ p q => p.by .yes q (q.by .yes p (.or p q))) (fun _ _ p q => p.by q .yes (q.by .yes (.imp p .no) (.imp p q)))
    (fun h => (not_says q).trans ⟨fun k => ⟨fun x => (h x).elim, fun x => (k x).elim⟩, fun k x => h (k.2 x)⟩)
    all_goals exact k h
    case no => exact nomatch h
    case yes => trivial
    cases e : Nat.beq i k
    cases f
    exact Iff.trans (by_says (P := (p.put _ b).says ρ σ → (q.put _ b).says ρ σ) _ (fun x => ⟨fun y _ => y, fun y => y x⟩) (fun x => ⟨fun _ y => (x y).elim, fun _ => trivial⟩)
    exact Iff.trans (by_says (P := (p.put _ b).says ρ σ ∧ (q.put _ b).says ρ σ) _ (fun x => ⟨fun y => ⟨x, y⟩, And.right⟩) (fun x => ⟨False.elim, fun y => x y.1⟩)
    exact Iff.trans (by_says (P := (p.put _ b).says ρ σ ∨ (q.put _ b).says ρ σ) _ (fun x => ⟨fun _ => .inl x, fun _ => trivial⟩) (fun x => ⟨.inr, fun y => y.resolve_left x⟩)
    have k : both (valid n (f.put f.first .yes)) (valid n (f.put f.first .no)) = true → f.says ρ σ := fun h =>
    show (pick (Nat.beq i k) b (.atom i)).says ρ σ ↔ _
    · cases Nat.eq_of_beq_eq_true e; exact hb
    · exact Iff.rfl
  (Classical.em c).imp (fun h => ⟨h, ite_eq_left h⟩) fun h => ⟨h, ite_eq_right h⟩
  all_goals exact hd
  by_says p (fun h => ⟨False.elim, fun k => k h⟩) (fun h => ⟨fun _ => h, fun _ => trivial⟩) Iff.rfl
  by_says p (fun h => ⟨fun k => ⟨fun _ => k, fun _ => h⟩, fun k => k.1 h⟩)
  case no => exact hn id
  case yes => exact hy trivial
  cases a
  cases f
  f.rec (fun _ => d) true false (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) fun _ _ _ _ => d
  f.rec (fun _ => d) y n (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) fun _ _ _ _ => d
  f.rec (fun i => nth True ρ i) True False (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∨ q) (fun _ _ p q => p → q)
  f.rec (fun i => pick (Nat.beq i k) b (.atom i)) .yes .no (fun _ _ p q => p.by q .no (q.by p .no (.and p q)))
  fuel.rec (fun _ => false) fun _ ih f => f.test (both (ih (f.put f.first .yes)) (ih (f.put f.first .no)))
  induction f with
  induction fuel generalizing f with
  l.rec (fun _ => d) fun x _ ih i => i.rec x fun j _ => ih j
  q.rhs_eq.mp (valid_says (σ := q.exps) _ (.imp _ _) e (q.lhs_eq.mpr h))
  | and p q h k =>
  | atom (i : Nat) | yes | no | and (p q : Fm) | or (p q : Fm) | imp (p q : Fm) | iff (p q : Fm) | same (p q : Fm)
  | atom i =>
  | iff p q h k => exact (alike_says _ _).trans (iff_congr h k)
  | imp p q h k =>
  | no => exact Iff.rfl
  | or p q h k =>
  | same p q h k => exact ((alike_says _ _).trans (iff_congr h k)).trans ⟨propext, Iff.of_eq⟩
  | succ n ih =>
  | yes => exact Iff.rfl
  | zero => exact nomatch h
  · exact nomatch h
  · exact ⟨rfl, h⟩
-- Copyright 2026 Anthropic PBC
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
-- SPDX-License-Identifier: Apache-2.0
/-! Tautologies, by cases on each atom in turn. -/
/-! The native operations, which run at numerals of any size. By hand in base. -/
/-- Expressions that run to s and to t. By hand in base: antt's reify finds them. -/
/-- f with the value b for the atom k, simplified. -/
/-- y, n or d, as f is yes, no or neither. -/
@[irreducible] def add (a b : Nat) : Nat := Nat.add a b
@[irreducible] def beq (a b : Nat) : Bool := Nat.beq a b
@[irreducible] def ble (a b : Nat) : Bool := Nat.ble a b
@[irreducible] def mul (a b : Nat) : Nat := Nat.mul a b
@[irreducible] def pow (a b : Nat) : Nat := Nat.pow a b
@[irreducible] def sub (a b : Nat) : Nat := Nat.sub a b
attribute [reducible] Solver.nth Solver.pick Solver.both Solver.Fm.says Solver.Fm.by Solver.Fm.not Solver.Fm.alike Solver.Fm.put Solver.Fm.first Solver.Fm.test Solver.valid Solver.implies
axiom add_eq (a b : Nat) : Nat.add a b = add a b
axiom beq_eq (a b : Nat) : Nat.beq a b = beq a b
axiom ble_eq (a b : Nat) : Nat.ble a b = ble a b
axiom mul_eq (a b : Nat) : Nat.mul a b = mul a b
axiom pow_eq (a b : Nat) : Nat.pow a b = pow a b
axiom sub_eq (a b : Nat) : Nat.sub a b = sub a b
axiom TrBase.both {p q : Prop} (hp : p) (hq : q) : p ∧ q
axiom TrBase.Reified {A : Type u} {B : Type v} {C : Type w} {E : Type x} (run : B → C → E → A) (s t : A) : Type (max u v w x)
axiom TrBase.Reified.env {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : B
axiom TrBase.Reified.exps {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : C
axiom TrBase.Reified.intro {A : Type u} {B : Type v} {C : Type w} {E : Type x} (run : B → C → E → A) (b : B) (c : C) (l r : E) : TrBase.Reified run (run b c l) (run b c r)
axiom TrBase.Reified.lhs {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : E
axiom TrBase.Reified.lhs_eq {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : run q.env q.exps q.lhs = s
axiom TrBase.Reified.rhs {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : E
axiom TrBase.Reified.rhs_eq {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : run q.env q.exps q.rhs = t
def both (a b : Bool) : Bool := a.rec false b
def Fm.alike (p q : Fm) : Fm := p.by q q.not (q.by p p.not (.iff p q))
def Fm.by (f y n d : Fm) : Fm :=
def Fm.first (f : Fm) : Nat := f.rec (fun i => i) 0 0 (fun _ _ p _ => p) (fun _ _ p _ => p) (fun _ _ p _ => p) (fun _ _ p _ => p) fun _ _ p _ => p
def Fm.not (p : Fm) : Fm := p.by .no .yes (.imp p .no)
def Fm.put (f : Fm) (k : Nat) (b : Fm) : Fm :=
def Fm.says (ρ : List Prop) (_ : List Nat) (f : Fm) : Prop :=
def Fm.test (f : Fm) (d : Bool) : Bool :=
def implies (fuel : Nat) (h g : Fm) : Bool := valid fuel (.imp h g)
def nth {α : Type u} (d : α) (l : List α) : Nat → α :=
def pick {β : Type u} (b : Bool) (x y : β) : β := b.rec y x
def valid (fuel : Nat) : Fm → Bool :=
end Solver
end TrBase.Fast
import Init.Classical
inductive Fm where
namespace Solver
namespace TrBase.Fast
noncomputable section
open Solver TrBase
prelude
set_option allowUnsafeReducibility true in
set_option autoImplicit false
theorem alike_says (p q : Fm) : (p.alike q).says ρ σ ↔ (p.says ρ σ ↔ q.says ρ σ) :=
theorem both_true {a b : Bool} (h : both a b = true) : a = true ∧ b = true := by
theorem by_says {P : Prop} (f : Fm) {y n d : Fm} (hy : f.says ρ σ → (y.says ρ σ ↔ P)) (hn : ¬ f.says ρ σ → (n.says ρ σ ↔ P)) (hd : d.says ρ σ ↔ P) :
theorem by_tauto {G : Prop} (q : Reified Fm.says True G) (e : implies 40 q.lhs q.rhs = true) : G := tauto trivial q e
theorem ite_cases {α : Sort u} (c : Prop) [Decidable c] (a b : α) : c ∧ ite c a b = a ∨ ¬ c ∧ ite c a b = b :=
theorem leibniz {α : Sort u} (P : α → Prop) (x y : α) (h : x = y) : P x ↔ P y := h ▸ Iff.rfl
theorem not_says (p : Fm) : p.not.says ρ σ ↔ ¬ p.says ρ σ :=
theorem put_says {k : Nat} {b : Fm} (hb : b.says ρ σ ↔ nth True ρ k) (f : Fm) : (f.put k b).says ρ σ ↔ f.says ρ σ := by
theorem tauto {H G : Prop} (h : H) (q : Reified Fm.says H G) (e : implies 40 q.lhs q.rhs = true) : G :=
theorem valid_says (fuel : Nat) (f : Fm) (h : valid fuel f = true) : f.says ρ σ := by
universe u v w x
variable {ρ : List Prop} {σ : List Nat}
