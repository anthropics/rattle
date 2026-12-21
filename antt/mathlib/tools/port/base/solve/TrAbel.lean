-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrRing
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.TypeTags.Basic
/-! Equations in commutative groups and in modules: a normal form is a list of atoms with their coefficients. -/
set_option autoImplicit false
universe u v
noncomputable section
namespace Solver
open Nf

inductive Vec where
  | vec (i : Nat) | zero | add (a b : Vec) | neg (a : Vec) | sub (a b : Vec)
  | smul (c : Expr) (a : Vec) | nsmul (e : Exp) (a : Vec)

structure Acts (R : Type u) (V : Type v) where
  neg : V → V
  sub : V → V → V
  smul : R → V → V

def Vec.run {R : Type u} {V : Type v} [CommSemiring R] [AddCommMonoid V] (X : More R) (Y : Acts R V) (τ : List V) (ρσ : List R × List Nat) (e : Vec) : V :=
  e.rec (fun i => nth 0 τ i) 0 (fun _ _ a b => a + b) (fun _ a => Y.neg a) (fun _ _ a b => Y.sub a b)
    (fun c _ a => Y.smul (c.run X ρσ.1 ρσ.2) a) (fun e _ a => e.run ρσ.2 • a)

inductive Lin where
  | nil | cons (i : Nat) (c : Nf) (rest : Lin)
def Lin.keep (i : Nat) (c : Nf) (r : Lin) : Lin := pick (c.is 0) r (.cons i c r)
def Lin.merge (F : Flags) (i : Nat) (c : Nf) (r : Lin) (f : Lin → Lin) (t : Lin) : Lin :=
  t.rec (.cons i c r) fun j d s ih => byOrd (cmpNat i j) (.cons i c (f (.cons j d s))) (.keep i (Nf.add F c d) (f s)) (.cons j d ih)
def Lin.add (F : Flags) (s : Lin) : Lin → Lin := s.rec (fun t => t) fun i c r ih => Lin.merge F i c r ih
def Lin.scale (F : Flags) (k : Nf) (s : Lin) : Lin := s.rec .nil fun i c _ ih => .keep i (Nf.mul F k c) ih
def Lin.same (s : Lin) : Lin → Bool :=
  s.rec (fun t => t.rec true fun _ _ _ _ => false) fun i c _ ih t => t.rec false fun j d r _ => both (Nat.beq i j) (both (Solver.same c d) (ih r))
/-- whole: the scalars are the natural numbers. -/
def Vec.norm (F : Flags) (group whole : Bool) (e : Vec) : Lin :=
  e.rec (fun i => .cons i unit .nil) .nil (fun _ _ a b => Lin.add F a b) (fun _ a => pick group (Lin.scale F (const .minus) a) a)
    (fun _ _ a b => pick group (Lin.add F a (Lin.scale F (const .minus) b)) a) (fun c _ a => pick whole a (Lin.scale F (c.norm F) a))
    fun e _ a => Lin.scale F e.norm a
def matching (F : Flags) (group whole : Bool) (a b : Vec) : Bool := (a.norm F group whole).same (b.norm F group whole)
structure Kind where
  flags : Flags
  group : Bool
  whole : Bool
def agree (k : Kind) (a b : Vec) : Bool := matching k.flags k.group k.whole a b

variable {R : Type u} {V : Type v} [CommSemiring R] [AddCommMonoid V] [Module R V] {F : Flags} {M : Model R} {τ : Nat → V}
def Lin.val (M : Model R) (τ : Nat → V) : Lin → V
  | .nil => 0
  | .cons i c r => M.val c • τ i + r.val M τ
theorem lin_keep (i : Nat) (c : Nf) (r : Lin) : (Lin.keep i c r).val M τ = M.val c • τ i + r.val M τ :=
  pick_ind (Lin.val M τ · = _) (fun e => by rw [is_zero e, val_zero, zero_smul, zero_add]) fun _ => rfl
theorem lin_add (h : Laws F M) (s t : Lin) : (Lin.add F s t).val M τ = s.val M τ + t.val M τ := by
  induction s generalizing t with
  | nil => exact (zero_add _).symm
  | cons i c r ih =>
    induction t with
    | nil => exact (add_zero _).symm
    | cons j d s ih' =>
      refine ord_ind (Lin.val M τ · = _) ?_ (fun e => ?_) ?_
      · exact (congrArg (_ + ·) (ih _)).trans (add_assoc _ _ _).symm
      · cases cmpNat_eq e
        exact (lin_keep i _ (Lin.add F r s)).trans (by rw [val_add h, add_smul, ih, add_add_add_comm]; rfl)
      · exact (congrArg (_ + ·) ih').trans (add_left_comm _ _ _)
theorem lin_scale (h : Laws F M) (k : Nf) (s : Lin) : (Lin.scale F k s).val M τ = M.val k • s.val M τ := by
  induction s with
  | nil => exact (smul_zero _).symm
  | cons i c r ih => exact (lin_keep _ _ _).trans (by rw [val_mul h, mul_smul, Lin.val, smul_add, ← ih]; rfl)
theorem lin_same {s t : Lin} (h : s.same t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
