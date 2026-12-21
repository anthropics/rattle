-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

prelude
import Init.Classical
/-! Tautologies, by cases on each atom in turn. -/
set_option autoImplicit false
universe u v w x

/-- Expressions that run to s and to t. By hand in base: antt's reify finds them. -/
axiom TrBase.Reified {A : Type u} {B : Type v} {C : Type w} {E : Type x} (run : B → C → E → A) (s t : A) : Type (max u v w x)
axiom TrBase.Reified.env {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : B
axiom TrBase.Reified.exps {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : C
axiom TrBase.Reified.lhs {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : E
axiom TrBase.Reified.rhs {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : E
axiom TrBase.Reified.lhs_eq {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : run q.env q.exps q.lhs = s
axiom TrBase.Reified.rhs_eq {A : Type u} {B : Type v} {C : Type w} {E : Type x} {run : B → C → E → A} {s t : A} (q : TrBase.Reified run s t) : run q.env q.exps q.rhs = t
axiom TrBase.Reified.intro {A : Type u} {B : Type v} {C : Type w} {E : Type x} (run : B → C → E → A) (b : B) (c : C) (l r : E) : TrBase.Reified run (run b c l) (run b c r)
axiom TrBase.both {p q : Prop} (hp : p) (hq : q) : p ∧ q

/-! The native operations, which run at numerals of any size. By hand in base. -/
namespace TrBase.Fast
@[irreducible] def add (a b : Nat) : Nat := Nat.add a b
@[irreducible] def mul (a b : Nat) : Nat := Nat.mul a b
@[irreducible] def sub (a b : Nat) : Nat := Nat.sub a b
@[irreducible] def pow (a b : Nat) : Nat := Nat.pow a b
@[irreducible] def beq (a b : Nat) : Bool := Nat.beq a b
@[irreducible] def ble (a b : Nat) : Bool := Nat.ble a b
axiom add_eq (a b : Nat) : Nat.add a b = add a b
axiom mul_eq (a b : Nat) : Nat.mul a b = mul a b
axiom sub_eq (a b : Nat) : Nat.sub a b = sub a b
axiom pow_eq (a b : Nat) : Nat.pow a b = pow a b
axiom beq_eq (a b : Nat) : Nat.beq a b = beq a b
axiom ble_eq (a b : Nat) : Nat.ble a b = ble a b
end TrBase.Fast

noncomputable section
namespace Solver
def nth {α : Type u} (d : α) (l : List α) : Nat → α :=
  l.rec (fun _ => d) fun x _ ih i => i.rec x fun j _ => ih j
def pick {β : Type u} (b : Bool) (x y : β) : β := b.rec y x
def both (a b : Bool) : Bool := a.rec false b
theorem both_true {a b : Bool} (h : both a b = true) : a = true ∧ b = true := by
  cases a
  · exact nomatch h
  · exact ⟨rfl, h⟩

inductive Fm where
  | atom (i : Nat) | yes | no | and (p q : Fm) | or (p q : Fm) | imp (p q : Fm) | iff (p q : Fm) | same (p q : Fm)
def Fm.says (ρ : List Prop) (_ : List Nat) (f : Fm) : Prop :=
  f.rec (fun i => nth True ρ i) True False (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∨ q) (fun _ _ p q => p → q)
    (fun _ _ p q => p ↔ q) fun _ _ p q => p = q
/-- y, n or d, as f is yes, no or neither. -/
def Fm.by (f y n d : Fm) : Fm :=
  f.rec (fun _ => d) y n (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) fun _ _ _ _ => d
def Fm.not (p : Fm) : Fm := p.by .no .yes (.imp p .no)
def Fm.alike (p q : Fm) : Fm := p.by q q.not (q.by p p.not (.iff p q))
/-- f with the value b for the atom k, simplified. -/
def Fm.put (f : Fm) (k : Nat) (b : Fm) : Fm :=
  f.rec (fun i => pick (Nat.beq i k) b (.atom i)) .yes .no (fun _ _ p q => p.by q .no (q.by p .no (.and p q)))
    (fun _ _ p q => p.by .yes q (q.by .yes p (.or p q))) (fun _ _ p q => p.by q .yes (q.by .yes (.imp p .no) (.imp p q)))
    (fun _ _ p q => p.alike q) fun _ _ p q => p.alike q
def Fm.first (f : Fm) : Nat := f.rec (fun i => i) 0 0 (fun _ _ p _ => p) (fun _ _ p _ => p) (fun _ _ p _ => p) (fun _ _ p _ => p) fun _ _ p _ => p
