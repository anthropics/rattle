

    f (∏ᶠ x, g x) = ∏ᶠ x, f (g x) := by
    f (∑ᶠ x, g x) = ∑ᶠ x, f (g x) := by
  rw [finprod_eq_dif, finprod_eq_dif, apply_dite f, f.map_one]
  rw [finsum_eq_dif, finsum_eq_dif, apply_dite f, f.map_zero]
-- Authors: Kexing Ying, Kevin Buzzard, Yury Kudryashov
-- Copyright (c) 2020 Kexing Ying and Kevin Buzzard. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! A sum over the proofs of a proposition, by cases: Lean's proofs go through `PLift` at that proposition. -/
import Mathlib.Algebra.BigOperators.Finprod
open scoped Classical
theorem TrOv.AddMonoidHom.map_finsum_Prop {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {p : Prop} (f : M →+ N) (g : p → M) :
theorem TrOv.MonoidHom.map_finprod_Prop {M N : Type*} [CommMonoid M] [CommMonoid N] {p : Prop} (f : M →* N) (g : p → M) :
