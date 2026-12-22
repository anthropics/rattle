















    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpace 𝕜 h.complement), IsImmersionAtOfComplement h.complement I J n f x :=
    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpace 𝕜 h.complement), IsImmersionOfComplement h.complement I J n f :=
    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpace 𝕜 h.complement), IsSubmersionAtOfComplement h.complement I J n f x :=
    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpace 𝕜 h.complement), IsSubmersionOfComplement h.complement I J n f :=
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω} {f : M → N} {x : M}
  Classical.choose_spec h
  Classical.choose_spec h
  Classical.choose_spec h
  Classical.choose_spec h
  intros; rename_i h; exact Classical.choose (Classical.choose_spec h.complement_spec)
  intros; rename_i h; exact Classical.choose (Classical.choose_spec h.complement_spec)
  intros; rename_i h; exact Classical.choose (Classical.choose_spec h.complement_spec)
  intros; rename_i h; exact Classical.choose (Classical.choose_spec h.complement_spec)
  intros; rename_i h; exact Classical.choose h.complement_spec
  intros; rename_i h; exact Classical.choose h.complement_spec
  intros; rename_i h; exact Classical.choose h.complement_spec
  intros; rename_i h; exact Classical.choose h.complement_spec
  intros; rename_i h; exact Classical.choose_spec (Classical.choose_spec h.complement_spec)
  intros; rename_i h; exact Classical.choose_spec (Classical.choose_spec h.complement_spec)
  intros; rename_i h; exact Classical.choose_spec (Classical.choose_spec h.complement_spec)
  intros; rename_i h; exact Classical.choose_spec (Classical.choose_spec h.complement_spec)
-- Authors: Michael Rothgang
-- Authors: Michael Rothgang, Samantha Naranjo Guevara
-- Copyright (c) 2025 Michael Rothgang. All rights reserved.
-- Copyright (c) 2025 Michael Rothgang. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! The structure of a chosen complement, chosen at the complement's own name. Changed from Mathlib's definitions. -/
@[reducible] noncomputable def TrOv.Manifold.IsImmersion.instNormedAddCommGroupComplement : type_of% @IsImmersion.instNormedAddCommGroupComplement.{a, b, c, d, e, g, i} := by
@[reducible] noncomputable def TrOv.Manifold.IsImmersion.instNormedSpaceComplement : type_of% @IsImmersion.instNormedSpaceComplement.{a, b, c, d, e, g, i} := by
@[reducible] noncomputable def TrOv.Manifold.IsImmersionAt.instNormedAddCommGroupComplement : type_of% @IsImmersionAt.instNormedAddCommGroupComplement.{a, b, c, d, e, g, i} := by
@[reducible] noncomputable def TrOv.Manifold.IsImmersionAt.instNormedSpaceComplement : type_of% @IsImmersionAt.instNormedSpaceComplement.{a, b, c, d, e, g, i} := by
@[reducible] noncomputable def TrOv.Manifold.IsSubmersion.instNormedAddCommGroupComplement : type_of% @IsSubmersion.instNormedAddCommGroupComplement.{a, b, c, d, e, g, i} := by
@[reducible] noncomputable def TrOv.Manifold.IsSubmersion.instNormedSpaceComplement : type_of% @IsSubmersion.instNormedSpaceComplement.{a, b, c, d, e, g, i} := by
@[reducible] noncomputable def TrOv.Manifold.IsSubmersionAt.instNormedAddCommGroupComplement : type_of% @IsSubmersionAt.instNormedAddCommGroupComplement.{a, b, c, d, e, g, i} := by
@[reducible] noncomputable def TrOv.Manifold.IsSubmersionAt.instNormedSpaceComplement : type_of% @IsSubmersionAt.instNormedSpaceComplement.{a, b, c, d, e, g, i} := by
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Submersion
open Manifold
open scoped ContDiff
theorem Manifold.IsImmersion.complement_spec (h : IsImmersion I J n f) :
theorem Manifold.IsImmersionAt.complement_spec (h : IsImmersionAt I J n f x) :
theorem Manifold.IsSubmersion.complement_spec (h : IsSubmersion I J n f) :
theorem Manifold.IsSubmersionAt.complement_spec (h : IsSubmersionAt I J n f x) :
theorem TrOv.Manifold.IsImmersion.isImmersionOfComplement_complement : type_of% @IsImmersion.isImmersionOfComplement_complement.{a, b, c, d, e, g, i} := by
theorem TrOv.Manifold.IsImmersionAt.isImmersionAtOfComplement_complement : type_of% @IsImmersionAt.isImmersionAtOfComplement_complement.{a, b, c, d, e, g, i} := by
theorem TrOv.Manifold.IsSubmersion.isSubmersionOfComplement_complement : type_of% @IsSubmersion.isSubmersionOfComplement_complement.{a, b, c, d, e, g, i} := by
theorem TrOv.Manifold.IsSubmersionAt.isSubmersionAtOfComplement_complement : type_of% @IsSubmersionAt.isSubmersionAtOfComplement_complement.{a, b, c, d, e, g, i} := by
universe a b c d e g i
variable {𝕜 E E' H G M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
