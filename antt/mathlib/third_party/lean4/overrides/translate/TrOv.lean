











    (TrBase.drop_proof (fun b => b.Reflects (0 < y ∧ y ≤ x)) _ _ _ (Decidable.reflects_decide _))
    (TrBase.drop_proof (fun b => b.Reflects (0 < y ∧ y ≤ x)) _ _ _ (Decidable.reflects_decide _))
    by_cases hle : y ≤ x
    by_cases hle : y ≤ x
    if hy : 0 < y then Nat.div.go y hy x.succ x (Nat.lt_succ_self _) else 0 := by
    if hy : 0 < y then Nat.modCore.go y hy x.succ x (Nat.lt_succ_self _) else x := by
    Nat.div.go y hy fuel x h = x / y := by
    Nat.modCore x y = if 0 < y ∧ y ≤ x then Nat.modCore (x - y) y else x :=
    Nat.modCore.go y hy fuel x h = Nat.modCore x y := by
    rw [Nat.div.go, Nat.div_eq_ite x y]
    rw [Nat.modCore.go, Nat.modCore_eq x y]
    · rw [dite_eq_left hle, ite_eq_left ⟨hy, hle⟩, ih]
    · rw [dite_eq_left hle, ite_eq_left ⟨hy, hle⟩, ih]
    · rw [dite_eq_right hle, ite_eq_right (fun h => hle h.2)]
    · rw [dite_eq_right hle, ite_eq_right (fun h => hle h.2)]
  (TrBase.div_steps x y).trans
  (TrBase.mod_steps x y).trans
  @Bool.rec (fun _ => Nat) 0 (Nat.add (Nat.div (Nat.sub x y) y) 1) (and (Nat.ble 1 y) (Nat.ble y x))
  @Bool.rec (fun _ => Nat) x (Nat.modCore (Nat.sub x y) y) (and (Nat.ble 1 y) (Nat.ble y x))
  @Bool.rec (fun _ => α) e t b = @Bool.rec (fun x => M x → α) (fun _ => e) (fun _ => t) b h
  by_cases hy : 0 < y
  by_cases hy : 0 < y
  by_cases hy : 0 < y
  by_cases hy : 0 < y
  induction fuel generalizing x with
  induction fuel generalizing x with
  Nat.le_of_ble_eq_true (TrBase.mod_below x y (Nat.ble_eq_true_of_le hy))
  show x / y = _
  show x / y = _
  | succ fuel ih =>
  | succ fuel ih =>
  | zero => exact absurd h (Nat.not_lt_zero _)
  | zero => exact absurd h (Nat.not_lt_zero _)
  · rw [dite_eq_left hy, TrNat.div_go]
  · rw [dite_eq_left hy, TrNat.div_go]
  · rw [dite_eq_left hy, TrNat.modCore_go]
  · rw [dite_eq_left hy, TrNat.modCore_go]
  · rw [dite_eq_right hy, Nat.div_eq_ite, ite_eq_right (fun h => hy h.1)]
  · rw [dite_eq_right hy, Nat.div_eq_ite, ite_eq_right (fun h => hy h.1)]
  · rw [dite_eq_right hy, Nat.modCore_eq, ite_eq_right (fun h => hy h.1)]
  · rw [dite_eq_right hy, Nat.modCore_eq, ite_eq_right (fun h => hy h.1)]
-- `Nat.brecOn`, which the clauses don't have.
-- Authors: Leonardo de Moura
-- Authors: Leonardo de Moura
-- Authors: Leonardo de Moura, Mario Carneiro
-- Copyright (c) 2016 Microsoft Corporation. All rights reserved.
-- Copyright (c) 2019 Microsoft Corporation. All rights reserved.
-- Copyright (c) 2020 Microsoft Corporation. All rights reserved.
-- For the same reason, the equation between `Nat.modCore` and its body in Lean needs a proof.
-- In the base that power runs in unary, so the sizes are written as `BitVec` writes them.
-- In the base, `Nat.div` and `Nat.modCore` are antt's native operations, which don't unfold to
-- Lean has numerals here, and computes `2 ^ 32` to see `Fin UInt32.size` as the field of `BitVec 32`.
-- Lean's bodies. Lean's proofs of the next three unfold them, so these use the lemmas of the base.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- The base has these operations by clauses. Lean's proofs unfold the compiled recursion over
-- The same equation for `Nat.div`; then both equations again, under the name `eq_def`.
/-! Overrides. run.sh dumps this file beside the library, and the translator takes the proof or body
abbrev TrOv.UInt16.size : Nat := 2 ^ 16
abbrev TrOv.UInt32.size : Nat := 2 ^ 32
abbrev TrOv.UInt64.size : Nat := 2 ^ 64
abbrev TrOv.UInt8.size : Nat := 2 ^ 8
axiom TrBase.div_steps (x y : Nat) : Nat.div x y =
axiom TrBase.drop_proof {α : Type u} (M : Bool → Prop) (e t : α) (b : Bool) (h : M b) :
axiom TrBase.mod_below (x y : Nat) (h : Nat.ble 1 y = true) : Nat.ble (Nat.succ (Nat.modCore x y)) y = true
axiom TrBase.mod_steps (x y : Nat) : Nat.modCore x y =
import Init
NAMES.tsv maps each to a lemma that src/Base/NatLaws.antt proves. `TrNat` holds helpers. -/
of `TrOv.X` in place of that of `X`, which has the same type. The `TrBase` axioms aren't assumed:
set_option autoImplicit false
theorem TrNat.div_go (y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel) :
theorem TrNat.modCore_go (y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel) :
theorem TrOv.Nat.add.eq_def : type_of% @Nat.add.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.beq.eq_def : type_of% @Nat.beq.eq_def := fun x y => by cases x <;> cases y <;> rfl
theorem TrOv.Nat.ble.eq_def : type_of% @Nat.ble.eq_def := fun x y => by cases x <;> cases y <;> rfl
theorem TrOv.Nat.div.eq_1 (x y : Nat) : Nat.div x y =
theorem TrOv.Nat.div.eq_def : type_of% @TrOv.Nat.div.eq_1 := fun x y => by
theorem TrOv.Nat.div_eq_ite (x y : Nat) : x / y = if 0 < y ∧ y ≤ x then (x - y) / y + 1 else 0 :=
theorem TrOv.Nat.modCore.eq_1 (x y : Nat) : Nat.modCore x y =
theorem TrOv.Nat.modCore.eq_def : type_of% @TrOv.Nat.modCore.eq_1 := fun x y => by
theorem TrOv.Nat.modCore_eq (x y : Nat) :
theorem TrOv.Nat.modCore_lt {x y : Nat} (hy : 0 < y) : Nat.modCore x y < y :=
theorem TrOv.Nat.mul.eq_def : type_of% @Nat.mul.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.pow.eq_def : type_of% @Nat.pow.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.shiftLeft.eq_def : type_of% @Nat.shiftLeft.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.shiftRight.eq_def : type_of% @Nat.shiftRight.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.sub.eq_def : type_of% @Nat.sub.eq_def := fun _ y => by cases y <;> rfl
universe u v
