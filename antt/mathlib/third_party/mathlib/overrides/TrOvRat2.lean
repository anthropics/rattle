
  __ := Rat.addCommGroup
  __ := Rat.commMonoid
  intCast := fun n => n
  intCast_negSucc n := Rat.intCast_neg (n + 1 : ℕ)
  intCast_ofNat := Rat.intCast_natCast
  left_distrib := Rat.mul_add
  mul_zero := Rat.mul_zero
  natCast n := @Nat.cast ℚ Rat.instNatCast n
  natCast_succ n := Rat.natCast_add n 1
  natCast_zero := rfl
  right_distrib := Rat.add_mul
  zero_mul := Rat.zero_mul
-- Authors: Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Mathlib's ring of rationals, changed: it casts a natural number as Lean's core does. -/
@[instance_reducible] def TrOv.Rat.commRing : CommRing ℚ where
import Mathlib.Algebra.Ring.Rat
