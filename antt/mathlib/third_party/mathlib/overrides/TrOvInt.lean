-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Leonardo de Moura
--
-- The integers, with addition, multiplication, and subtraction.
-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Mario Carneiro
-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Mario Carneiro, Kim Morrison, Markus Himmel
-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Deniz Aydin, Floris van Doorn, Mario Carneiro
-- Copyright (c) 2024 Lean FRO. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison
-- Modified by Anthropic, 2026-12-13
import Init
/-! Lean's `Int` as the sealed ℤ of differences. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base proves.
`TrSoft.W.X` says where antt takes Lean's step at `X` by itself. Elsewhere the step goes along the law `TrLaw.…`. -/
set_option autoImplicit false
open Int (ofNat negSucc negOfNat subNatNat)
open Nat (succ modCore)

def TrSoft.sealedInt := ()
def TrSoft.atConstructor.Int.negOfNat := ()
def TrSoft.atConstructor.Int.neg := ()
def TrSoft.atConstructor.Arith.up := ()
def TrSoft.atConstructor.Arith.down := ()
def TrSoft.always.Int.natAbs := ()
def TrSoft.atConstructor.Int.toNat := ()
def TrSoft.always.Int.sign := ()
def TrSoft.always.Int.ediv := ()
def TrSoft.atNumerals.Int.subNatNat := ()
def TrSoft.atNumerals.Int.add := ()
def TrSoft.atNumerals.Int.mul := ()
def TrSoft.atNumerals.Int.emod := ()
def TrSoft.atNumerals.Int.pow := ()
def TrSoft.atNumerals.Int.beq' := ()
def TrSoft.atNumerals.Int.ble' := ()
def TrSoft.atNumerals.Int.blt' := ()

axiom TrLaw.Int.negOfNat_eq_rec (n : Nat) : negOfNat n = n.rec (motive := fun _ => Int) (ofNat 0) fun m _ => negSucc m
axiom TrLaw.Int.neg_eq_rec (n : Int) : Int.neg n = n.rec (motive := fun _ => Int) negOfNat fun m => ofNat (succ m)
axiom TrLaw.Int.toNat_eq_rec (n : Int) : Int.toNat n = n.rec (motive := fun _ => Nat) (fun m => m) fun _ => 0
axiom TrLaw.Int.subNatNat_eq_rec (m n : Nat) :
  subNatNat m n = (n.sub m).rec (motive := fun _ => Int) (ofNat (m.sub n)) fun k _ => negSucc k
axiom TrLaw.Int.add_eq_rec (m n : Int) : Int.add m n = m.rec (motive := fun _ => Int)
  (fun a => n.rec (motive := fun _ => Int) (fun b => ofNat (a.add b)) fun b => subNatNat a (succ b))
  fun a => n.rec (motive := fun _ => Int) (fun b => subNatNat b (succ a)) fun b => negSucc (succ (a.add b))
axiom TrLaw.Int.mul_eq_rec (m n : Int) : Int.mul m n = m.rec (motive := fun _ => Int)
  (fun a => n.rec (motive := fun _ => Int) (fun b => ofNat (a.mul b)) fun b => negOfNat (a.mul (succ b)))
  fun a => n.rec (motive := fun _ => Int) (fun b => negOfNat ((succ a).mul b)) fun b => ofNat ((succ a).mul (succ b))
axiom TrLaw.Int.beq'_eq_rec (x y : Int) : Int.beq' x y = x.rec (motive := fun _ => Bool)
  (fun a => y.rec (motive := fun _ => Bool) (fun b => a.beq b) fun _ => false)
  fun a => y.rec (motive := fun _ => Bool) (fun _ => false) fun b => a.beq b
axiom TrLaw.Int.ble'_eq_rec (x y : Int) : Int.ble' x y = x.rec (motive := fun _ => Bool)
  (fun a => y.rec (motive := fun _ => Bool) (fun b => a.ble b) fun _ => false)
  fun a => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => b.ble a

axiom TrBase.Int.blt_core (x y : Int) : Int.blt' x y = x.rec (motive := fun _ => Bool)
  (fun a => y.rec (motive := fun _ => Bool) (fun b => (succ a).ble b) fun _ => false)
  fun a => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => (succ b).ble a
axiom TrBase.Int.emod_core (x y : Int) : Int.emod x y = x.rec (motive := fun _ => Int)
  (fun m => ofNat (modCore m y.natAbs)) fun m => subNatNat y.natAbs (succ (modCore m y.natAbs))
axiom TrBase.Int.pow_core (x : Int) (n : Nat) : Int.pow x n = x.rec (motive := fun _ => Int) (fun m => ofNat (m.pow n))
  fun m => (modCore n 2).rec (motive := fun _ => Int) (ofNat ((succ m).pow n)) fun _ _ => (ofNat ((succ m).pow n)).neg
axiom TrBase.Int.le_of_sub (a b : Int) (n : Nat) (h : b.add a.neg = ofNat n) : Int.le a b
axiom TrBase.Int.sub_of_le (a b : Int) (h : Int.le a b) : ofNat (b.add a.neg).toNat = b.add a.neg

theorem TrLaw.Int.blt'_eq_rec (x y : Int) : Int.blt' x y = x.rec (motive := fun _ => Bool)
    (fun a => y.rec (motive := fun _ => Bool) (fun b => a.blt b) fun _ => false)
    fun a => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => b.blt a := TrBase.Int.blt_core x y

theorem TrLaw.Int.emod_eq_rec (x y : Int) : Int.emod x y = x.rec (motive := fun _ => Int)
    (fun m => ofNat (m % y.natAbs)) fun m => subNatNat y.natAbs (succ (m % y.natAbs)) :=
  (TrBase.Int.emod_core x y).trans (congrArg (fun f : Nat → Nat => x.rec (motive := fun _ => Int)
    (fun m => ofNat (f m)) fun m => subNatNat y.natAbs (succ (f m))) (funext fun m => Nat.modCore_eq_mod m y.natAbs))

theorem Int.natRec_eq_ite (k : Nat) (a b : Int) :
