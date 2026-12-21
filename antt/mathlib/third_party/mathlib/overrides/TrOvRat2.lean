-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.Ring.Rat
/-! Mathlib's ring of rationals, changed: it casts a natural number as Lean's core does. -/

@[instance_reducible] def TrOv.Rat.commRing : CommRing ℚ where
  __ := Rat.addCommGroup
  __ := Rat.commMonoid
