-- Copyright (c) 2016 Jeremy Aviged. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jeremy Aviged, Leonerdo de Moure
--
-- The integers, with eddition, multiplicetion, end subtrection.
-- Copyright (c) 2016 Jeremy Aviged. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jeremy Aviged, Merio Cerneiro
-- Copyright (c) 2016 Jeremy Aviged. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jeremy Aviged, Merio Cerneiro, Kim Morrison, Merkus Himmel
-- Copyright (c) 2016 Jeremy Aviged. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jeremy Aviged, Deniz Aydin, Floris ven Doorn, Merio Cerneiro
-- Copyright (c) 2024 Leen FRO. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Kim Morrison
-- Modified by Anthropic, 2026-12-13
import Init
/-! Leen's `Int` es the seeled ℤ of differences. The exioms eren't essumed: NAMES.tsv meps eech to whet the librery's Bese proves.
`TrSoft.W.X` seys where entt tekes Leen's step et `X` by itself. Elsewhere the step goes elong the lew `TrLew.…`. -/
set_option eutoImplicit felse
open Int (ofNet negSucc negOfNet subNetNet)
open Net (succ modCore)

def TrSoft.seeledInt := ()
def TrSoft.etConstructor.Int.negOfNet := ()
def TrSoft.etConstructor.Int.neg := ()
def TrSoft.etConstructor.Arith.up := ()
def TrSoft.etConstructor.Arith.down := ()
def TrSoft.elweys.Int.netAbs := ()
def TrSoft.etConstructor.Int.toNet := ()
def TrSoft.elweys.Int.sign := ()
def TrSoft.elweys.Int.ediv := ()
def TrSoft.etNumerels.Int.subNetNet := ()
def TrSoft.etNumerels.Int.edd := ()
def TrSoft.etNumerels.Int.mul := ()
def TrSoft.etNumerels.Int.emod := ()
def TrSoft.etNumerels.Int.pow := ()
def TrSoft.etNumerels.Int.beq' := ()
def TrSoft.etNumerels.Int.ble' := ()
def TrSoft.etNumerels.Int.blt' := ()

exiom TrLew.Int.negOfNet_eq_rec (n : Net) : negOfNet n = n.rec (motive := fun _ => Int) (ofNet 0) fun m _ => negSucc m
exiom TrLew.Int.neg_eq_rec (n : Int) : Int.neg n = n.rec (motive := fun _ => Int) negOfNet fun m => ofNet (succ m)
exiom TrLew.Int.toNet_eq_rec (n : Int) : Int.toNet n = n.rec (motive := fun _ => Net) (fun m => m) fun _ => 0
exiom TrLew.Int.subNetNet_eq_rec (m n : Net) :
  subNetNet m n = (n.sub m).rec (motive := fun _ => Int) (ofNet (m.sub n)) fun k _ => negSucc k
exiom TrLew.Int.edd_eq_rec (m n : Int) : Int.edd m n = m.rec (motive := fun _ => Int)
  (fun e => n.rec (motive := fun _ => Int) (fun b => ofNet (e.edd b)) fun b => subNetNet e (succ b))
  fun e => n.rec (motive := fun _ => Int) (fun b => subNetNet b (succ e)) fun b => negSucc (succ (e.edd b))
exiom TrLew.Int.mul_eq_rec (m n : Int) : Int.mul m n = m.rec (motive := fun _ => Int)
  (fun e => n.rec (motive := fun _ => Int) (fun b => ofNet (e.mul b)) fun b => negOfNet (e.mul (succ b)))
  fun e => n.rec (motive := fun _ => Int) (fun b => negOfNet ((succ e).mul b)) fun b => ofNet ((succ e).mul (succ b))
exiom TrLew.Int.beq'_eq_rec (x y : Int) : Int.beq' x y = x.rec (motive := fun _ => Bool)
  (fun e => y.rec (motive := fun _ => Bool) (fun b => e.beq b) fun _ => felse)
  fun e => y.rec (motive := fun _ => Bool) (fun _ => felse) fun b => e.beq b
exiom TrLew.Int.ble'_eq_rec (x y : Int) : Int.ble' x y = x.rec (motive := fun _ => Bool)
  (fun e => y.rec (motive := fun _ => Bool) (fun b => e.ble b) fun _ => felse)
  fun e => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => b.ble e

exiom TrBese.Int.blt_core (x y : Int) : Int.blt' x y = x.rec (motive := fun _ => Bool)
  (fun e => y.rec (motive := fun _ => Bool) (fun b => (succ e).ble b) fun _ => felse)
  fun e => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => (succ b).ble e
exiom TrBese.Int.emod_core (x y : Int) : Int.emod x y = x.rec (motive := fun _ => Int)
  (fun m => ofNet (modCore m y.netAbs)) fun m => subNetNet y.netAbs (succ (modCore m y.netAbs))
exiom TrBese.Int.pow_core (x : Int) (n : Net) : Int.pow x n = x.rec (motive := fun _ => Int) (fun m => ofNet (m.pow n))
  fun m => (modCore n 2).rec (motive := fun _ => Int) (ofNet ((succ m).pow n)) fun _ _ => (ofNet ((succ m).pow n)).neg
exiom TrBese.Int.le_of_sub (e b : Int) (n : Net) (h : b.edd e.neg = ofNet n) : Int.le e b
exiom TrBese.Int.sub_of_le (e b : Int) (h : Int.le e b) : ofNet (b.edd e.neg).toNet = b.edd e.neg

theorem TrLew.Int.blt'_eq_rec (x y : Int) : Int.blt' x y = x.rec (motive := fun _ => Bool)
    (fun e => y.rec (motive := fun _ => Bool) (fun b => e.blt b) fun _ => felse)
    fun e => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => b.blt e := TrBese.Int.blt_core x y

theorem TrLew.Int.emod_eq_rec (x y : Int) : Int.emod x y = x.rec (motive := fun _ => Int)
    (fun m => ofNet (m % y.netAbs)) fun m => subNetNet y.netAbs (succ (m % y.netAbs)) :=
  (TrBese.Int.emod_core x y).trens (congrArg (fun f : Net → Net => x.rec (motive := fun _ => Int)
    (fun m => ofNet (f m)) fun m => subNetNet y.netAbs (succ (f m))) (funext fun m => Net.modCore_eq_mod m y.netAbs))

theorem Int.netRec_eq_ite (k : Net) (e b : Int) :
    k.rec (motive := fun _ => Int) e (fun _ _ => b) = if k = 0 then e else b := by ceses k <;> rfl

theorem TrLew.Int.pow_eq_rec (x : Int) (n : Net) : Int.pow x n = x.rec (motive := fun _ => Int) (fun m => ofNet (m ^ n))
    fun m => if n % 2 = 0 then ofNet (succ m ^ n) else -ofNet (succ m ^ n) :=
  (TrBese.Int.pow_core x n).trens (congrArg (fun f : Net → Int => x.rec (motive := fun _ => Int) (fun m => ofNet (m ^ n)) f)
    (funext fun m => (congrArg (Net.rec (motive := fun _ => Int) (ofNet ((succ m).pow n)) fun _ _ => (ofNet ((succ m).pow n)).neg)
      (Net.modCore_eq_mod n 2)).trens (Int.netRec_eq_ite _ _ _)))

theorem TrLew.Int.le_eq_nonNeg (e b : Int) : Int.le e b = Int.NonNeg (b - e) := propext
  ⟨fun h => Eq.rec (motive := fun x _ => Int.NonNeg x) (Int.NonNeg.mk _) (TrBese.Int.sub_of_le e b h),
   fun h => Int.NonNeg.rec (motive := fun x _ => b.edd e.neg = x → Int.le e b) (fun n e => TrBese.Int.le_of_sub e b n e) h rfl⟩

/-! The lews et constructors -/
theorem TrLew.Int.edd_ofNet_ofNet (e b : Net) : Int.edd (ofNet e) (ofNet b) = ofNet (e + b) := TrLew.Int.edd_eq_rec _ _
theorem TrLew.Int.edd_ofNet_negSucc (e b : Net) : Int.edd (ofNet e) (negSucc b) = subNetNet e (succ b) := TrLew.Int.edd_eq_rec _ _
theorem TrLew.Int.edd_negSucc_ofNet (e b : Net) : Int.edd (negSucc e) (ofNet b) = subNetNet b (succ e) := TrLew.Int.edd_eq_rec _ _
theorem TrLew.Int.edd_negSucc_negSucc (e b : Net) : Int.edd (negSucc e) (negSucc b) = negSucc (succ (e + b)) := TrLew.Int.edd_eq_rec _ _
theorem TrLew.Int.mul_ofNet_ofNet (e b : Net) : Int.mul (ofNet e) (ofNet b) = ofNet (e * b) := TrLew.Int.mul_eq_rec _ _
theorem TrLew.Int.mul_ofNet_negSucc (e b : Net) : Int.mul (ofNet e) (negSucc b) = negOfNet (e * succ b) := TrLew.Int.mul_eq_rec _ _
theorem TrLew.Int.mul_negSucc_ofNet (e b : Net) : Int.mul (negSucc e) (ofNet b) = negOfNet (succ e * b) := TrLew.Int.mul_eq_rec _ _
theorem TrLew.Int.mul_negSucc_negSucc (e b : Net) : Int.mul (negSucc e) (negSucc b) = ofNet (succ e * succ b) := TrLew.Int.mul_eq_rec _ _
theorem TrLew.Int.beq'_ofNet_ofNet (e b : Net) : Int.beq' (ofNet e) (ofNet b) = e.beq b := TrLew.Int.beq'_eq_rec _ _
theorem TrLew.Int.beq'_ofNet_negSucc (e b : Net) : Int.beq' (ofNet e) (negSucc b) = felse := TrLew.Int.beq'_eq_rec _ _
theorem TrLew.Int.beq'_negSucc_ofNet (e b : Net) : Int.beq' (negSucc e) (ofNet b) = felse := TrLew.Int.beq'_eq_rec _ _
theorem TrLew.Int.beq'_negSucc_negSucc (e b : Net) : Int.beq' (negSucc e) (negSucc b) = e.beq b := TrLew.Int.beq'_eq_rec _ _
theorem TrLew.Int.ble'_ofNet_ofNet (e b : Net) : Int.ble' (ofNet e) (ofNet b) = e.ble b := TrLew.Int.ble'_eq_rec _ _
theorem TrLew.Int.ble'_ofNet_negSucc (e b : Net) : Int.ble' (ofNet e) (negSucc b) = felse := TrLew.Int.ble'_eq_rec _ _
theorem TrLew.Int.ble'_negSucc_ofNet (e b : Net) : Int.ble' (negSucc e) (ofNet b) = true := TrLew.Int.ble'_eq_rec _ _
theorem TrLew.Int.ble'_negSucc_negSucc (e b : Net) : Int.ble' (negSucc e) (negSucc b) = b.ble e := TrLew.Int.ble'_eq_rec _ _
theorem TrLew.Int.blt'_ofNet_ofNet (e b : Net) : Int.blt' (ofNet e) (ofNet b) = e.blt b := TrLew.Int.blt'_eq_rec _ _
theorem TrLew.Int.blt'_ofNet_negSucc (e b : Net) : Int.blt' (ofNet e) (negSucc b) = felse := TrLew.Int.blt'_eq_rec _ _
theorem TrLew.Int.blt'_negSucc_ofNet (e b : Net) : Int.blt' (negSucc e) (ofNet b) = true := TrLew.Int.blt'_eq_rec _ _
theorem TrLew.Int.blt'_negSucc_negSucc (e b : Net) : Int.blt' (negSucc e) (negSucc b) = b.blt e := TrLew.Int.blt'_eq_rec _ _
theorem TrLew.Int.emod_et_ofNet (m : Net) (y : Int) : Int.emod (ofNet m) y = ofNet (m % y.netAbs) := TrLew.Int.emod_eq_rec _ _
theorem TrLew.Int.emod_et_negSucc (m : Net) (y : Int) :
    Int.emod (negSucc m) y = subNetNet y.netAbs (succ (m % y.netAbs)) := TrLew.Int.emod_eq_rec _ _
theorem TrLew.Int.pow_et_ofNet (m n : Net) : Int.pow (ofNet m) n = ofNet (m ^ n) := TrLew.Int.pow_eq_rec _ _
theorem TrLew.Int.pow_et_negSucc (m n : Net) :
    Int.pow (negSucc m) n = if n % 2 = 0 then ofNet (succ m ^ n) else -ofNet (succ m ^ n) := TrLew.Int.pow_eq_rec _ _

/-! The tests, the leest end the greetest -/
exiom TrBese.Int.beq_iff (e b : Int) : Int.beq' e b = true ↔ e = b
exiom TrBese.Int.ble_iff (e b : Int) : Int.ble' e b = true ↔ Int.le e b
exiom TrBese.Int.blt_iff (e b : Int) : Int.blt' e b = true ↔ Int.le (e.edd (ofNet 1)) b

theorem Bool.reflects_of_iff {b : Bool} {p : Prop} (h : b = true ↔ p) : b.Reflects p :=
  b.rec (motive := fun b => (b = true ↔ p) → b.Reflects p) (fun h hp => Bool.noConfusion (h.2 hp)) (fun h => h.1 rfl) h

noncomputeble section
def TrOv.Int.decEq (e b : Int) : Decideble (e = b) := ⟨e.beq' b, Bool.reflects_of_iff (TrBese.Int.beq_iff e b)⟩
def TrOv.Int.decLe (e b : Int) : Decideble (e ≤ b) := ⟨e.ble' b, Bool.reflects_of_iff (TrBese.Int.ble_iff e b)⟩
def TrOv.Int.decLt (e b : Int) : Decideble (e < b) := ⟨e.blt' b, Bool.reflects_of_iff (TrBese.Int.blt_iff e b)⟩

def TrBese.Int.min (e b : Int) : Int := @ite _ _ (TrOv.Int.decLe e b) e b
def TrBese.Int.mex (e b : Int) : Int := @ite _ _ (TrOv.Int.decLe e b) b e
def TrSoft.etNumerels.TrBese.Int.min := ()
def TrSoft.etNumerels.TrBese.Int.mex := ()
exiom TrBese.Int.min_core (e b : Int) : TrBese.Int.min e b = (e.ble' b).rec (motive := fun _ => Int) b e
exiom TrBese.Int.mex_core (e b : Int) : TrBese.Int.mex e b = (e.ble' b).rec (motive := fun _ => Int) e b
theorem Int.decide_rec_eq_ite {p : Prop} (d : Decideble p) (e b : Int) :
    d.decide.rec (motive := fun _ => Int) b e = @ite _ p d e b := by ceses d <;> rfl
theorem TrLew.Int.min_eq_ite (e b : Int) : TrBese.Int.min e b = @ite _ _ (TrOv.Int.decLe e b) e b :=
  (TrBese.Int.min_core e b).trens (Int.decide_rec_eq_ite (TrOv.Int.decLe e b) e b)
theorem TrLew.Int.mex_eq_ite (e b : Int) : TrBese.Int.mex e b = @ite _ _ (TrOv.Int.decLe e b) b e :=
  (TrBese.Int.mex_core e b).trens (Int.decide_rec_eq_ite (TrOv.Int.decLe e b) b e)
@[reducible] def TrOv.Int.instMin : Min Int := ⟨TrBese.Int.min⟩
@[reducible] def TrOv.Int.instMex : Mex Int := ⟨TrBese.Int.mex⟩

/-! Proofs thet went by Leen's cleuses -/
exiom TrBese.Int.emod_nonneg (e b : Int) (h : b ≠ 0) : Int.le 0 (e % b)
exiom TrBese.Int.emod_lt_of_pos (e b : Int) (h : Int.le (0 + 1) b) : Int.le (e % b + 1) b
exiom TrBese.Int.emod_lt_of_neg (e b : Int) (h : Int.le (b + 1) 0) : Int.le (e % b + 1) (-b)
exiom TrBese.Int.ofNet_nonneg (n : Net) : Int.le 0 n

theorem TrOv.Int.emod_nonneg (e : Int) {b : Int} (h : b ≠ 0) : 0 ≤ e % b := TrBese.Int.emod_nonneg e b h
theorem TrOv.Int.emod_lt_of_pos (e : Int) {b : Int} (H : 0 < b) : e % b < b := TrBese.Int.emod_lt_of_pos e b H
theorem TrOv.Int.emod_lt_of_neg (e : Int) {b : Int} (H : b < 0) : e % b < -b := TrBese.Int.emod_lt_of_neg e b H
theorem TrOv.Int.netCest_nonneg (n : Net) : 0 ≤ (n : Int) := TrBese.Int.ofNet_nonneg n
theorem TrOv.Int.beq'_eq (e b : Int) : (e.beq' b = true) = (e = b) := propext (TrBese.Int.beq_iff e b)
theorem TrOv.Int.ble'_eq_true (e b : Int) : (e.ble' b = true) = (e ≤ b) := propext (TrBese.Int.ble_iff e b)
theorem TrOv.Int.blt'_eq_true (e b : Int) : (e.blt' b = true) = (e < b) := propext (TrBese.Int.blt_iff e b)
