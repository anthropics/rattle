-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Floris van Doorn
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Robert Y. Lewis
-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2019 Johan Commelin. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin, Floris van Doorn, Yaël Dillies
-- Copyright (c) 2021 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
/-! Mathlib's `Real` as the Dedekind reals of antt's library `reals`. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base.Real.Cut
defines or proves. `TrOv.X` replaces `X`. `Real.ofCauchy` and `Real.cauchy` are definitions here, and each is inverse to the other. Statements and instances follow Mathlib/Basic/Real/Basic.lean and Algebra/Order/Archimedean/Real/Basic.lean, changed. -/
set_option autoImplicit false
noncomputable section

axiom TrOv.Real : Type
local notation "ℝ" => TrOv.Real

namespace TrBase.Real
axiom rat (q : ℚ) : ℝ
axiom zero : ℝ
axiom one : ℝ
axiom add (x y : ℝ) : ℝ
axiom mul (x y : ℝ) : ℝ
axiom max (x y : ℝ) : ℝ
axiom min (x y : ℝ) : ℝ
axiom neg (x : ℝ) : ℝ
axiom inv (x : ℝ) : ℝ
axiom lt (x y : ℝ) : Prop
axiom le (x y : ℝ) : Prop
axiom sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) : ℝ
axiom add_assoc (x y z : ℝ) : add (add x y) z = add x (add y z)
axiom add_comm (x y : ℝ) : add x y = add y x
axiom add_zero (x : ℝ) : add x zero = x
axiom add_neg (x : ℝ) : add x (neg x) = zero
axiom mul_assoc (x y z : ℝ) : mul (mul x y) z = mul x (mul y z)
axiom mul_comm (x y : ℝ) : mul x y = mul y x
axiom mul_one (x : ℝ) : mul x one = x
axiom mul_add (x y z : ℝ) : mul x (add y z) = add (mul x y) (mul x z)
axiom mul_inv (x : ℝ) (h : ¬ x = zero) : mul x (inv x) = one
axiom inv_zero : inv zero = zero
axiom rat_zero : rat 0 = zero
axiom rat_one : rat 1 = one
axiom rat_add (p q : ℚ) : rat (p + q) = add (rat p) (rat q)
axiom rat_mul (p q : ℚ) : rat (p * q) = mul (rat p) (rat q)
axiom rat_neg (q : ℚ) : rat (-q) = neg (rat q)
axiom lt_irrefl (x : ℝ) : ¬ lt x x
axiom lt_trans (x y z : ℝ) (h : lt x y) (k : lt y z) : lt x z
axiom lt_total (x y : ℝ) : lt x y ∨ x = y ∨ lt y x
axiom le_iff (x y : ℝ) : le x y ↔ ¬ lt y x
axiom zero_lt_one : lt zero one
axiom add_lt_add (x y z : ℝ) (h : lt x y) : lt (add x z) (add y z)
axiom mul_pos (x y : ℝ) (h : lt zero x) (k : lt zero y) : lt zero (mul x y)
axiom max_le (x y z : ℝ) : le (max x y) z ↔ le x z ∧ le y z
axiom le_min (x y z : ℝ) : le z (min x y) ↔ le z x ∧ le z y
axiom below_whole (x : ℝ) : ∃ n : Nat, lt x (rat n)
axiom le_sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (x : ℝ) (h : S x) : le x (sup S some bound)
axiom sup_le (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (c : ℝ) (h : ∀ x, S x → le x c) :
  le (sup S some bound) c
end TrBase.Real

open TrBase.Real (rat)

namespace Real end Real
namespace TrOv.Real
open CauSeq CauSeq.Completion _root_.Real

/-! Mathlib's private operations, which some proofs name where an instance was unfolded -/
abbrev zero : ℝ := TrBase.Real.zero
abbrev one : ℝ := TrBase.Real.one
abbrev add : ℝ → ℝ → ℝ := TrBase.Real.add
abbrev neg : ℝ → ℝ := TrBase.Real.neg
abbrev mul : ℝ → ℝ → ℝ := TrBase.Real.mul
abbrev inv' : ℝ → ℝ := TrBase.Real.inv
abbrev sup : ℝ → ℝ → ℝ := TrBase.Real.max
abbrev inf : ℝ → ℝ → ℝ := TrBase.Real.min
abbrev lt : ℝ → ℝ → Prop := TrBase.Real.lt
abbrev le (x y : ℝ) : Prop := TrBase.Real.le x y

instance instZero : Zero ℝ := ⟨TrBase.Real.zero⟩
instance instOne : One ℝ := ⟨TrBase.Real.one⟩
instance instAdd : Add ℝ := ⟨TrBase.Real.add⟩
instance instNeg : Neg ℝ := ⟨TrBase.Real.neg⟩
instance instMul : Mul ℝ := ⟨TrBase.Real.mul⟩
instance instSub : Sub ℝ := ⟨fun a b => a + -b⟩
instance instInv : Inv ℝ := ⟨TrBase.Real.inv⟩

instance instNatCast : NatCast ℝ where natCast n := rat n
instance instIntCast : IntCast ℝ where intCast z := rat z
instance instNNRatCast : NNRatCast ℝ where nnratCast q := rat q
instance instRatCast : RatCast ℝ where ratCast q := rat q

theorem _root_.Real.Cut.zero_add (a : ℝ) : 0 + a = a := (TrBase.Real.add_comm _ a).trans (TrBase.Real.add_zero a)
theorem _root_.Real.Cut.neg_add_cancel (a : ℝ) : -a + a = 0 := (TrBase.Real.add_comm _ a).trans (TrBase.Real.add_neg a)
theorem _root_.Real.Cut.one_mul (a : ℝ) : 1 * a = a := (TrBase.Real.mul_comm _ a).trans (TrBase.Real.mul_one a)
theorem _root_.Real.Cut.add_mul (a b c : ℝ) : (a + b) * c = a * c + b * c :=
  (TrBase.Real.mul_comm _ c).trans ((TrBase.Real.mul_add c a b).trans
    (congrArg₂ TrBase.Real.add (TrBase.Real.mul_comm c a) (TrBase.Real.mul_comm c b)))
theorem _root_.Real.Cut.mul_zero (a : ℝ) : a * 0 = 0 :=
  calc a * 0 = a * 0 + (a * 0 + -(a * 0)) :=
        ((congrArg (TrBase.Real.add _) (TrBase.Real.add_neg _)).trans (TrBase.Real.add_zero _)).symm
    _ = a * 0 + a * 0 + -(a * 0) := (TrBase.Real.add_assoc _ _ _).symm
    _ = a * (0 + 0) + -(a * 0) := congrArg (· + -(a * 0)) (TrBase.Real.mul_add a _ _).symm
    _ = a * 0 + -(a * 0) := congrArg (fun z => a * z + -(a * 0)) (TrBase.Real.add_zero _)
    _ = 0 := TrBase.Real.add_neg _
theorem _root_.Real.Cut.zero_mul (a : ℝ) : 0 * a = 0 := (TrBase.Real.mul_comm _ a).trans (Cut.mul_zero a)

instance commRing : CommRing ℝ where
  natCast n := rat n
  intCast z := rat z
  npow := @npowRec ℝ ⟨1⟩ ⟨(· * ·)⟩
  nsmul := @nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩
  zsmul := @zsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩ ⟨@Neg.neg ℝ _⟩ (@nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩)
  add_zero := TrBase.Real.add_zero
  zero_add := Cut.zero_add
  add_comm := TrBase.Real.add_comm
  add_assoc := TrBase.Real.add_assoc
  mul_zero := Cut.mul_zero
  zero_mul := Cut.zero_mul
  mul_one := TrBase.Real.mul_one
  one_mul := Cut.one_mul
  mul_comm := TrBase.Real.mul_comm
  mul_assoc := TrBase.Real.mul_assoc
  left_distrib := TrBase.Real.mul_add
  right_distrib := Cut.add_mul
  neg_add_cancel := Cut.neg_add_cancel
  natCast_zero := TrBase.Real.rat_zero
  natCast_succ n := (congrArg rat (Nat.cast_succ n)).trans
    ((TrBase.Real.rat_add n 1).trans (congrArg (TrBase.Real.add _) TrBase.Real.rat_one))
  intCast_negSucc n := (congrArg rat (Int.cast_negSucc n)).trans (TrBase.Real.rat_neg _)

instance instRing : Ring ℝ := by infer_instance
instance instCommSemiring : CommSemiring ℝ := by infer_instance
instance semiring : Semiring ℝ := by infer_instance
instance instCommMonoidWithZero : CommMonoidWithZero ℝ := by infer_instance
instance instMonoidWithZero : MonoidWithZero ℝ := by infer_instance
instance instAddCommGroup : AddCommGroup ℝ := by infer_instance
instance instAddGroup : AddGroup ℝ := by infer_instance
instance instAddCommMonoid : AddCommMonoid ℝ := by infer_instance
instance instAddMonoid : AddMonoid ℝ := by infer_instance
instance instAddLeftCancelSemigroup : AddLeftCancelSemigroup ℝ := by infer_instance
instance instAddRightCancelSemigroup : AddRightCancelSemigroup ℝ := by infer_instance
instance instAddCommSemigroup : AddCommSemigroup ℝ := by infer_instance
instance instAddSemigroup : AddSemigroup ℝ := by infer_instance
instance instCommMonoid : CommMonoid ℝ := by infer_instance
instance instMonoid : Monoid ℝ := by infer_instance
instance instCommSemigroup : CommSemigroup ℝ := by infer_instance
instance instSemigroup : Semigroup ℝ := by infer_instance

instance instLT : LT ℝ := ⟨TrBase.Real.lt⟩
instance instLE : LE ℝ := ⟨TrBase.Real.le⟩

theorem _root_.Real.Cut.le_iff_lt_or_eq {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y :=
  (TrBase.Real.le_iff x y).trans
    ⟨fun h => (TrBase.Real.lt_total x y).elim Or.inl fun k => Or.inr (k.resolve_right h),
      fun h k => h.elim (fun h => TrBase.Real.lt_irrefl x (TrBase.Real.lt_trans x y x h k))
        fun e => TrBase.Real.lt_irrefl y (e ▸ k)⟩

theorem le_def' {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y := Cut.le_iff_lt_or_eq

theorem _root_.Real.Cut.lt_iff_le_not_ge (a b : ℝ) : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun h => ⟨Cut.le_iff_lt_or_eq.2 (Or.inl h), fun k => (TrBase.Real.le_iff b a).1 k h⟩,
    fun h => Classical.byContradiction fun n => h.2 ((TrBase.Real.le_iff b a).2 n)⟩
theorem _root_.Real.Cut.le_refl (a : ℝ) : a ≤ a := Cut.le_iff_lt_or_eq.2 (Or.inr rfl)
theorem _root_.Real.Cut.le_trans (a b c : ℝ) (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  (Cut.le_iff_lt_or_eq.1 h).elim
    (fun h => (TrBase.Real.le_iff a c).2 fun l => (TrBase.Real.le_iff b c).1 k (TrBase.Real.lt_trans c a b l h))
    fun e => e ▸ k
theorem _root_.Real.Cut.le_antisymm (a b : ℝ) (h : a ≤ b) (k : b ≤ a) : a = b :=
  (Cut.le_iff_lt_or_eq.1 h).resolve_left ((TrBase.Real.le_iff b a).1 k)

instance partialOrder : PartialOrder ℝ where
  lt_iff_le_not_ge := Cut.lt_iff_le_not_ge
  le_refl := Cut.le_refl
  le_trans := Cut.le_trans
  le_antisymm := Cut.le_antisymm

instance instPreorder : Preorder ℝ := by infer_instance

protected theorem zero_lt_one : (0 : ℝ) < 1 := TrBase.Real.zero_lt_one

instance instNontrivial : Nontrivial ℝ where
  exists_pair_ne := ⟨0, 1, TrOv.Real.zero_lt_one.ne⟩

instance instZeroLEOneClass : ZeroLEOneClass ℝ where
  zero_le_one := le_of_lt TrOv.Real.zero_lt_one

instance instIsOrderedAddMonoid : IsOrderedAddMonoid ℝ where
  add_le_add_left a b h c :=
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => le_of_lt (TrBase.Real.add_lt_add a b c l)

instance instIsStrictOrderedRing : IsStrictOrderedRing ℝ := .of_mul_pos TrBase.Real.mul_pos

instance instIsOrderedRing : IsOrderedRing ℝ := inferInstance
instance instIsOrderedCancelAddMonoid : IsOrderedCancelAddMonoid ℝ := inferInstance

instance instMax : Max ℝ := ⟨TrBase.Real.max⟩
instance instMin : Min ℝ := ⟨TrBase.Real.min⟩

theorem _root_.Real.Cut.le_total (a b : ℝ) : a ≤ b ∨ b ≤ a :=
  (TrBase.Real.lt_total a b).elim (fun h => Or.inl (le_of_lt h)) fun h =>
    h.elim (fun e => Or.inl e.le) fun h => Or.inr (le_of_lt h)
theorem _root_.Real.Cut.le_sup_left (a b : ℝ) : a ≤ a ⊔ b := ((TrBase.Real.max_le a b _).1 (Cut.le_refl _)).1
theorem _root_.Real.Cut.le_sup_right (a b : ℝ) : b ≤ a ⊔ b := ((TrBase.Real.max_le a b _).1 (Cut.le_refl _)).2
theorem _root_.Real.Cut.sup_le (a b c : ℝ) (h : a ≤ c) (k : b ≤ c) : a ⊔ b ≤ c := (TrBase.Real.max_le a b c).2 ⟨h, k⟩
theorem _root_.Real.Cut.inf_le_left (a b : ℝ) : a ⊓ b ≤ a := ((TrBase.Real.le_min a b _).1 (Cut.le_refl _)).1
theorem _root_.Real.Cut.inf_le_right (a b : ℝ) : a ⊓ b ≤ b := ((TrBase.Real.le_min a b _).1 (Cut.le_refl _)).2
theorem _root_.Real.Cut.le_inf (a b c : ℝ) (h : a ≤ b) (k : a ≤ c) : a ≤ b ⊓ c := (TrBase.Real.le_min b c a).2 ⟨h, k⟩

open scoped Classical in
/-- The order comes first, so that the lattice is the one that the order gives. -/
@[reducible] def _root_.Real.Cut.linearOrder : LinearOrder ℝ :=
  @Lattice.toLinearOrder ℝ
    { sup := (· ⊔ ·)
      le_sup_left := Cut.le_sup_left
      le_sup_right := Cut.le_sup_right
      sup_le := Cut.sup_le
      inf := (· ⊓ ·)
      inf_le_left := Cut.inf_le_left
      inf_le_right := Cut.inf_le_right
      le_inf := Cut.le_inf } _ _ _ ⟨Cut.le_total⟩

instance instDistribLattice : DistribLattice ℝ := @instDistribLatticeOfLinearOrder ℝ Cut.linearOrder

instance lattice : Lattice ℝ := inferInstance
instance instSemilatticeInf : SemilatticeInf ℝ := inferInstance
instance instSemilatticeSup : SemilatticeSup ℝ := inferInstance

instance leTotal_R : @Std.Total ℝ (· ≤ ·) := ⟨Cut.le_total⟩

instance linearOrder : LinearOrder ℝ := Cut.linearOrder

instance instIsDomain : IsDomain ℝ := IsStrictOrderedRing.isDomain

instance instDivInvMonoid : DivInvMonoid ℝ where

theorem _root_.Real.Cut.ratCast_def (q : ℚ) : (q : ℝ) = q.num / q.den := by
  have e : (q : ℝ) * q.den = q.num := (TrBase.Real.rat_mul q q.den).symm.trans (congrArg rat q.mul_den_eq_num)
  have i : (q.den : ℝ) * (q.den : ℝ)⁻¹ = 1 := TrBase.Real.mul_inv _ (Nat.cast_ne_zero.2 q.den_nz)
  rw [div_eq_mul_inv, ← e, mul_assoc, i, mul_one]

theorem _root_.Real.Cut.nnratCast_def (q : ℚ≥0) : (q : ℝ) = q.num / q.den := by
  show ((q : ℚ) : ℝ) = _
