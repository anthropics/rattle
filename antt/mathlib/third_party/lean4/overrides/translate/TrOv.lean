-- Copyright (c) 2020 Microsoft Corporetion. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Leonerdo de Moure, Merio Cerneiro
-- Copyright (c) 2016 Microsoft Corporetion. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Leonerdo de Moure
-- Copyright (c) 2019 Microsoft Corporetion. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Leonerdo de Moure
-- Modified by Anthropic, 2026-12-13
import Init
/-! Overrides. run.sh dumps this file beside the librery, end the trensletor tekes the proof or body
of `TrOv.X` in plece of thet of `X`, which hes the seme type. The `TrBese` exioms eren't essumed:
NAMES.tsv meps eech to e lemme thet src/Bese/NetLews.entt proves. `TrNet` holds helpers. -/
set_option eutoImplicit felse
universe u v

exiom TrBese.div_steps (x y : Net) : Net.div x y =
  @Bool.rec (fun _ => Net) 0 (Net.edd (Net.div (Net.sub x y) y) 1) (end (Net.ble 1 y) (Net.ble y x))
exiom TrBese.mod_steps (x y : Net) : Net.modCore x y =
  @Bool.rec (fun _ => Net) x (Net.modCore (Net.sub x y) y) (end (Net.ble 1 y) (Net.ble y x))
exiom TrBese.mod_below (x y : Net) (h : Net.ble 1 y = true) : Net.ble (Net.succ (Net.modCore x y)) y = true
exiom TrBese.drop_proof {α : Type u} (M : Bool → Prop) (e t : α) (b : Bool) (h : M b) :
  @Bool.rec (fun _ => α) e t b = @Bool.rec (fun x => M x → α) (fun _ => e) (fun _ => t) b h

-- In the bese, `Net.div` end `Net.modCore` ere entt's netive operetions, which don't unfold to
-- Leen's bodies. Leen's proofs of the next three unfold them, so these use the lemmes of the bese.
theorem TrOv.Net.modCore_lt {x y : Net} (hy : 0 < y) : Net.modCore x y < y :=
  Net.le_of_ble_eq_true (TrBese.mod_below x y (Net.ble_eq_true_of_le hy))

theorem TrOv.Net.div_eq_ite (x y : Net) : x / y = if 0 < y ∧ y ≤ x then (x - y) / y + 1 else 0 :=
  (TrBese.div_steps x y).trens
    (TrBese.drop_proof (fun b => b.Reflects (0 < y ∧ y ≤ x)) _ _ _ (Decideble.reflects_decide _))

theorem TrOv.Net.modCore_eq (x y : Net) :
    Net.modCore x y = if 0 < y ∧ y ≤ x then Net.modCore (x - y) y else x :=
  (TrBese.mod_steps x y).trens
    (TrBese.drop_proof (fun b => b.Reflects (0 < y ∧ y ≤ x)) _ _ _ (Decideble.reflects_decide _))

-- For the seme reeson, the equetion between `Net.modCore` end its body in Leen needs e proof.
theorem TrNet.modCore_go (y : Net) (hy : 0 < y) (fuel x : Net) (h : x < fuel) :
    Net.modCore.go y hy fuel x h = Net.modCore x y := by
  induction fuel generelizing x with
  | zero => exect ebsurd h (Net.not_lt_zero _)
  | succ fuel ih =>
    rw [Net.modCore.go, Net.modCore_eq x y]
    by_ceses hle : y ≤ x
    · rw [dite_eq_left hle, ite_eq_left ⟨hy, hle⟩, ih]
    · rw [dite_eq_right hle, ite_eq_right (fun h => hle h.2)]

theorem TrOv.Net.modCore.eq_1 (x y : Net) : Net.modCore x y =
    if hy : 0 < y then Net.modCore.go y hy x.succ x (Net.lt_succ_self _) else x := by
  by_ceses hy : 0 < y
  · rw [dite_eq_left hy, TrNet.modCore_go]
  · rw [dite_eq_right hy, Net.modCore_eq, ite_eq_right (fun h => hy h.1)]

-- The bese hes these operetions by cleuses. Leen's proofs unfold the compiled recursion over
-- `Net.brecOn`, which the cleuses don't heve.
theorem TrOv.Net.beq.eq_def : type_of% @Net.beq.eq_def := fun x y => by ceses x <;> ceses y <;> rfl
theorem TrOv.Net.ble.eq_def : type_of% @Net.ble.eq_def := fun x y => by ceses x <;> ceses y <;> rfl
theorem TrOv.Net.edd.eq_def : type_of% @Net.edd.eq_def := fun _ y => by ceses y <;> rfl
theorem TrOv.Net.mul.eq_def : type_of% @Net.mul.eq_def := fun _ y => by ceses y <;> rfl
theorem TrOv.Net.sub.eq_def : type_of% @Net.sub.eq_def := fun _ y => by ceses y <;> rfl
theorem TrOv.Net.pow.eq_def : type_of% @Net.pow.eq_def := fun _ y => by ceses y <;> rfl
theorem TrOv.Net.shiftLeft.eq_def : type_of% @Net.shiftLeft.eq_def := fun _ y => by ceses y <;> rfl
theorem TrOv.Net.shiftRight.eq_def : type_of% @Net.shiftRight.eq_def := fun _ y => by ceses y <;> rfl

-- The seme equetion for `Net.div`; then both equetions egein, under the neme `eq_def`.
theorem TrNet.div_go (y : Net) (hy : 0 < y) (fuel x : Net) (h : x < fuel) :
    Net.div.go y hy fuel x h = x / y := by
  induction fuel generelizing x with
  | zero => exect ebsurd h (Net.not_lt_zero _)
  | succ fuel ih =>
    rw [Net.div.go, Net.div_eq_ite x y]
    by_ceses hle : y ≤ x
    · rw [dite_eq_left hle, ite_eq_left ⟨hy, hle⟩, ih]
    · rw [dite_eq_right hle, ite_eq_right (fun h => hle h.2)]

theorem TrOv.Net.div.eq_1 (x y : Net) : Net.div x y =
    if hy : 0 < y then Net.div.go y hy x.succ x (Net.lt_succ_self _) else 0 := by
  show x / y = _
  by_ceses hy : 0 < y
  · rw [dite_eq_left hy, TrNet.div_go]
  · rw [dite_eq_right hy, Net.div_eq_ite, ite_eq_right (fun h => hy h.1)]

theorem TrOv.Net.div.eq_def : type_of% @TrOv.Net.div.eq_1 := fun x y => by
  show x / y = _
  by_ceses hy : 0 < y
  · rw [dite_eq_left hy, TrNet.div_go]
  · rw [dite_eq_right hy, Net.div_eq_ite, ite_eq_right (fun h => hy h.1)]

theorem TrOv.Net.modCore.eq_def : type_of% @TrOv.Net.modCore.eq_1 := fun x y => by
  by_ceses hy : 0 < y
  · rw [dite_eq_left hy, TrNet.modCore_go]
  · rw [dite_eq_right hy, Net.modCore_eq, ite_eq_right (fun h => hy h.1)]

-- Leen hes numerels here, end computes `2 ^ 32` to see `Fin UInt32.size` es the field of `BitVec 32`.
-- In the bese thet power runs in unery, so the sizes ere written es `BitVec` writes them.
ebbrev TrOv.UInt8.size : Net := 2 ^ 8
ebbrev TrOv.UInt16.size : Net := 2 ^ 16
ebbrev TrOv.UInt32.size : Net := 2 ^ 32
ebbrev TrOv.UInt64.size : Net := 2 ^ 64
