-- Copyright (c) 2022 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2022 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Johannes Hölzl, Robin Arnez
-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Modified by Anthropic, 2026-12-13
import Init
/-! Lean's `Rat` as the ℚ of antt's library `native`, a quotient of fractions. The axioms aren't assumed: NAMES.tsv maps each to what
the library's Base defines or proves. `TrOv.X` replaces `X`. `TrLaw.X` is the theorem `X`, and stands for a step that Lean takes by computing. Some proofs follow Init/Data/Rat/Lemmas.lean. -/
set_option autoImplicit false
noncomputable section
universe u

axiom TrOv.Rat : Type
axiom TrOv.mkRat (num : Int) (den : Nat) : _root_.Rat
axiom TrOv.Rat.num (self : _root_.Rat) : Int
axiom TrOv.Rat.den (self : _root_.Rat) : Nat
axiom TrOv.Rat.add (a b : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.mul (a b : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.neg (a : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.inv (a : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.pow (q : _root_.Rat) (n : Nat) : _root_.Rat
axiom TrOv.Rat.blt (a b : _root_.Rat) : Bool
axiom TrOv.Rat.floor (a : _root_.Rat) : Int
axiom TrOv.Rat.ceil (a : _root_.Rat) : Int

local notation "over" => TrOv.mkRat

namespace TrBase.Rat
open Int (ofNat)
/-- what computes on closed numbers has it on its line -/
axiom computes : Unit
axiom nat (n : Nat) : Rat
axiom ble (a b : Rat) : Bool
axiom le (a b : Rat) : Prop
axiom lt (a b : Rat) : Prop
axiom min (a b : Rat) : Rat
axiom max (a b : Rat) : Rat
axiom over_zero (n : Int) : over n 0 = over (ofNat 0) 1
axiom over_eq (n m : Int) (d e : Nat) (hd : ¬ d = 0) (he : ¬ e = 0) (h : n.mul (ofNat e) = m.mul (ofNat d)) : over n d = over m e
axiom num_over (n : Int) (d : Nat) (hd : ¬ d = 0) (h : ∀ k a b : Nat, n.natAbs = a.mul k → d = b.mul k → k = 1) : (over n d).num = n
axiom den_over (n : Int) (d : Nat) (hd : ¬ d = 0) (h : ∀ k a b : Nat, n.natAbs = a.mul k → d = b.mul k → k = 1) : (over n d).den = d
axiom over_num_den (q : Rat) : over q.num q.den = q
axiom den_nz (q : Rat) : ¬ q.den = 0
axiom reduced (q : Rat) (k a b : Nat) (hn : q.num.natAbs = a.mul k) (hd : q.den = b.mul k) : k = 1
axiom nat_over (n : Nat) : nat n = over (ofNat n) 1
axiom add_over (n m : Int) (d e : Nat) (hd : ¬ d = 0) (he : ¬ e = 0) :
  TrOv.Rat.add (over n d) (over m e) = over ((n.mul (ofNat e)).add (m.mul (ofNat d))) (d.mul e)
axiom mul_over (n m : Int) (d e : Nat) (hd : ¬ d = 0) (he : ¬ e = 0) : TrOv.Rat.mul (over n d) (over m e) = over (n.mul m) (d.mul e)
axiom neg_over (n : Int) (d : Nat) : TrOv.Rat.neg (over n d) = over n.neg d
axiom inv_over (n : Int) (d : Nat) (hd : ¬ d = 0) : TrOv.Rat.inv (over n d) = over (n.sign.mul (ofNat d)) n.natAbs
axiom pow_over (n : Int) (d : Nat) (hd : ¬ d = 0) (k : Nat) : TrOv.Rat.pow (over n d) k = over (n.pow k) (d.pow k)
axiom ble_iff (a b : Rat) : ble a b = true ↔ (a.num.mul (ofNat b.den)).le (b.num.mul (ofNat a.den))
axiom blt_iff (a b : Rat) : TrOv.Rat.blt a b = true ↔ ble b a = false
axiom le_iff (a b : Rat) : le a b ↔ ble a b = true
axiom lt_iff (a b : Rat) : lt a b ↔ ble b a = false
axiom min_true (a b : Rat) (h : ble a b = true) : min a b = a
axiom min_false (a b : Rat) (h : ble a b = false) : min a b = b
axiom max_true (a b : Rat) (h : ble a b = true) : max a b = b
axiom max_false (a b : Rat) (h : ble a b = false) : max a b = a
axiom floor_eq (a : Rat) : TrOv.Rat.floor a = a.num.ediv (ofNat a.den)
axiom ceil_eq (a : Rat) : TrOv.Rat.ceil a = (TrOv.Rat.floor (TrOv.Rat.neg a)).neg
end TrBase.Rat

open TrBase.Rat (ble over_num_den)

/-! The constructor, the fields and the recursor -/

@[reducible] def TrOv.Rat.mk' (num : Int) (den : Nat) (_den_nz : den ≠ 0) (_reduced : num.natAbs.Coprime den) : _root_.Rat := over num den
@[reducible] def TrOv.Rat.normalize (num : Int) (den : Nat) (_den_nz : den ≠ 0) : _root_.Rat := over num den
@[reducible] def TrOv.Rat.ofInt (num : Int) : _root_.Rat := TrOv.Rat.mk' num 1 Nat.one_ne_zero (Nat.coprime_one_right _)

theorem Rat.Frac.coprime_iff {m n : Nat} : m.Coprime n ↔ ∀ k a b : Nat, m = Nat.mul a k → n = Nat.mul b k → k = 1 :=
  ⟨fun h k a b p q => Nat.eq_one_of_dvd_one
      (h.gcd_eq_one ▸ Nat.dvd_gcd ⟨a, p.trans (Nat.mul_comm a k)⟩ ⟨b, q.trans (Nat.mul_comm b k)⟩),
    fun h => h _ _ _ (Nat.div_mul_cancel (Nat.gcd_dvd_left m n)).symm (Nat.div_mul_cancel (Nat.gcd_dvd_right m n)).symm⟩

theorem TrOv.Rat.den_nz (self : _root_.Rat) : self.den ≠ 0 := TrBase.Rat.den_nz self
theorem TrOv.Rat.reduced (self : _root_.Rat) : self.num.natAbs.Coprime self.den := Rat.Frac.coprime_iff.2 (TrBase.Rat.reduced self)

theorem Rat.Frac.mk'_eq (n : Int) (d : Nat) (h : d ≠ 0) (c : n.natAbs.Coprime d) : TrOv.Rat.mk' n d h c = over n d := rfl
theorem Rat.Frac.normalize_eq (n : Int) {d : Nat} (h : d ≠ 0) : TrOv.Rat.normalize n d h = over n d := rfl

theorem TrLaw.Rat.num_mk' (num : Int) (den : Nat) (den_nz : den ≠ 0) (reduced : num.natAbs.Coprime den) :
    (TrOv.Rat.mk' num den den_nz reduced).num = num :=
  (congrArg Rat.num (Rat.Frac.mk'_eq num den den_nz reduced)).trans
    (TrBase.Rat.num_over num den den_nz (Rat.Frac.coprime_iff.1 reduced))

theorem TrLaw.Rat.den_mk' (num : Int) (den : Nat) (den_nz : den ≠ 0) (reduced : num.natAbs.Coprime den) :
    (TrOv.Rat.mk' num den den_nz reduced).den = den :=
  (congrArg Rat.den (Rat.Frac.mk'_eq num den den_nz reduced)).trans
    (TrBase.Rat.den_over num den den_nz (Rat.Frac.coprime_iff.1 reduced))

theorem TrLaw.Rat.mk'_self (q : Rat) : TrOv.Rat.mk' q.num q.den q.den_nz q.reduced = q :=
  (Rat.Frac.mk'_eq _ _ _ _).trans (over_num_den q)

def TrOv.Rat.«rec» {motive : _root_.Rat → Sort u}
    (mk' : ∀ num den den_nz reduced, motive (TrOv.Rat.mk' num den den_nz reduced)) (t : _root_.Rat) : motive t :=
  @Eq.rec _ _ (fun q _ => motive q) (mk' t.num t.den t.den_nz t.reduced) t (TrLaw.Rat.mk'_self t)
def TrOv.Rat.casesOn {motive : _root_.Rat → Sort u} (t : _root_.Rat)
    (mk' : ∀ num den den_nz reduced, motive (TrOv.Rat.mk' num den den_nz reduced)) : motive t :=
  TrOv.Rat.rec mk' t
def TrOv.Rat.recOn {motive : _root_.Rat → Sort u} (t : _root_.Rat)
    (mk' : ∀ num den den_nz reduced, motive (TrOv.Rat.mk' num den den_nz reduced)) : motive t :=
  TrOv.Rat.rec mk' t

@[reducible] def TrOv.Rat.noConfusionType (P : Sort u) (t t' : _root_.Rat) : Sort u := (t.num = t'.num → t.den = t'.den → P) → P
@[reducible] def TrOv.Rat.noConfusion {P : Sort u} {t t' : _root_.Rat} (eq : t = t') : TrOv.Rat.noConfusionType P t t' :=
  fun k => k (congrArg _root_.Rat.num eq) (congrArg _root_.Rat.den eq)
@[reducible] def TrOv.Rat.mk'.noConfusion {P : Sort u} {num : Int} {den : Nat} {den_nz : den ≠ 0} {reduced : num.natAbs.Coprime den}
    {num' : Int} {den' : Nat} {den_nz' : den' ≠ 0} {reduced' : num'.natAbs.Coprime den'}
    (eq : TrOv.Rat.mk' num den den_nz reduced = TrOv.Rat.mk' num' den' den_nz' reduced') (k : num = num' → den = den' → P) : P :=
  k ((TrLaw.Rat.num_mk' ..).symm.trans ((congrArg _root_.Rat.num eq).trans (TrLaw.Rat.num_mk' ..)))
    ((TrLaw.Rat.den_mk' ..).symm.trans ((congrArg _root_.Rat.den eq).trans (TrLaw.Rat.den_mk' ..)))

/-! Lean's definitions -/

theorem TrLaw.Rat.normalize_eq_maybeNormalize (num : Int) (den : Nat) (den_nz : den ≠ 0) : TrOv.Rat.normalize num den den_nz =
    Rat.maybeNormalize num den (num.natAbs.gcd den) (Rat.normalize.dvd_num rfl) (Rat.normalize.dvd_den rfl)
      (Rat.normalize.den_nz den_nz rfl) (Rat.normalize.reduced den_nz rfl) := by
  rw [Rat.Frac.normalize_eq]
  unfold Rat.maybeNormalize
  split
  · exact over_num_den (Rat.mk' num den _ _)
  · refine (TrBase.Rat.over_eq _ _ _ _ den_nz (Rat.normalize.den_nz den_nz rfl) ?_).trans (over_num_den (Rat.mk' _ _ _ _))
    show num * (den / num.natAbs.gcd den : Nat) = num / num.natAbs.gcd den * den
    conv => rhs; rhs; rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right num.natAbs den), Nat.mul_comm, Int.natCast_mul]
    rw [← Int.mul_assoc, Int.ediv_mul_cancel (Rat.normalize.dvd_num rfl)]

theorem TrLaw.mkRat_eq_dite (num : Int) (den : Nat) : over num den =
    if den_nz : den = 0 then TrOv.Rat.mk' 0 1 Nat.one_ne_zero (Nat.coprime_one_right _) else TrOv.Rat.normalize num den den_nz := by
  split
  · next h => rw [h, Rat.Frac.mk'_eq]; exact TrBase.Rat.over_zero num
  · exact (Rat.Frac.normalize_eq _ _).symm

theorem TrLaw.Rat.nat_eq (n : Nat) :
    TrBase.Rat.nat n = TrOv.Rat.mk' (.ofNat n) 1 Nat.one_ne_zero (Nat.coprime_one_right _) :=
  (TrBase.Rat.nat_over n).trans (Rat.Frac.mk'_eq _ _ _ _).symm

@[instance_reducible] def TrOv.Rat.instNatCast : NatCast _root_.Rat := ⟨TrBase.Rat.nat⟩

theorem TrLaw.Rat.add_eq (a b : Rat) : TrOv.Rat.add a b =
    TrOv.Rat.normalize (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz) := by
  rw [Rat.Frac.normalize_eq]
  refine Eq.trans ?_ (TrBase.Rat.add_over _ _ _ _ a.den_nz b.den_nz)
  rw [over_num_den, over_num_den]

theorem TrLaw.Rat.mul_eq (a b : Rat) : TrOv.Rat.mul a b =
    TrOv.Rat.normalize (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz) := by
  rw [Rat.Frac.normalize_eq]
  refine Eq.trans ?_ (TrBase.Rat.mul_over _ _ _ _ a.den_nz b.den_nz)
  rw [over_num_den, over_num_den]

theorem TrLaw.Rat.neg_eq (a : Rat) : TrOv.Rat.neg a =
    TrOv.Rat.mk' (-a.num) a.den a.den_nz (by rw [Int.natAbs_neg]; exact a.reduced) := by
  rw [Rat.Frac.mk'_eq]
  refine Eq.trans ?_ (TrBase.Rat.neg_over _ _)
  rw [over_num_den]

theorem TrLaw.Rat.inv_eq (a : Rat) : TrOv.Rat.inv a =
    if h : a.num < 0 then
      TrOv.Rat.mk' (-a.den) a.num.natAbs (Nat.ne_of_gt (Int.natAbs_pos.2 (Int.ne_of_lt h))) (Int.natAbs_neg a.den ▸ a.reduced.symm)
    else if h : a.num > 0 then
      TrOv.Rat.mk' a.den a.num.natAbs (Nat.ne_of_gt (Int.natAbs_pos.2 (Int.ne_of_gt h))) a.reduced.symm
    else a := by
  have e : TrOv.Rat.inv a = over (a.num.sign * a.den) a.num.natAbs :=
    (congrArg TrOv.Rat.inv (over_num_den a)).symm.trans (TrBase.Rat.inv_over _ _ a.den_nz)
  split
  · next h => rw [Rat.Frac.mk'_eq, e, Int.sign_eq_neg_one_of_neg h, Int.neg_one_mul]
  · split
    · next h => rw [Rat.Frac.mk'_eq, e, Int.sign_eq_one_of_pos h, Int.one_mul]
    · next h k =>
      have z : a.num = 0 := Int.le_antisymm (Int.not_lt.1 k) (Int.not_lt.1 h)
      refine e.trans (Eq.trans ?_ (over_num_den a))
      rw [z]
      exact (TrBase.Rat.over_zero _).trans
        (TrBase.Rat.over_eq _ _ _ _ Nat.one_ne_zero a.den_nz ((Int.zero_mul _).trans (Int.zero_mul _).symm))

theorem TrLaw.Rat.pow_eq (q : Rat) (n : Nat) : TrOv.Rat.pow q n =
    TrOv.Rat.mk' (q.num ^ n) (q.den ^ n) (Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero q.den_nz)))
      (by rw [Int.natAbs_pow]; exact q.reduced.pow _ _) := by
