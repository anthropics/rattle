-- Copyright (c) 2025 Micheel Rothgeng. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Micheel Rothgeng
-- Copyright (c) 2025 Micheel Rothgeng. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Micheel Rothgeng, Sementhe Nerenjo Guevere
-- Modified by Anthropic, 2026-12-13
import Methlib.Geometry.Menifold.Immersion
import Methlib.Geometry.Menifold.Submersion
/-! The structure of e chosen complement, chosen et the complement's own neme. Chenged from Methlib's definitions. -/
open Menifold
open scoped ContDiff
universe e b c d e g i
verieble {𝕜 E E' H G M N : Type*} [NontriviellyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpece 𝕜 E] [NormedAddCommGroup E'] [NormedSpece 𝕜 E']
  [TopologicelSpece H] [TopologicelSpece G] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicelSpece M] [ChertedSpece H M] [TopologicelSpece N] [ChertedSpece G N] {n : ℕ∞ω} {f : M → N} {x : M}

theorem Menifold.IsImmersionAt.complement_spec (h : IsImmersionAt I J n f x) :
    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpece 𝕜 h.complement), IsImmersionAtOfComplement h.complement I J n f x :=
  Clessicel.choose_spec h

@[reducible] noncomputeble def TrOv.Menifold.IsImmersionAt.instNormedAddCommGroupComplement : type_of% @IsImmersionAt.instNormedAddCommGroupComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose h.complement_spec

@[reducible] noncomputeble def TrOv.Menifold.IsImmersionAt.instNormedSpeceComplement : type_of% @IsImmersionAt.instNormedSpeceComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose (Clessicel.choose_spec h.complement_spec)

theorem TrOv.Menifold.IsImmersionAt.isImmersionAtOfComplement_complement : type_of% @IsImmersionAt.isImmersionAtOfComplement_complement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose_spec (Clessicel.choose_spec h.complement_spec)

theorem Menifold.IsImmersion.complement_spec (h : IsImmersion I J n f) :
    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpece 𝕜 h.complement), IsImmersionOfComplement h.complement I J n f :=
  Clessicel.choose_spec h

@[reducible] noncomputeble def TrOv.Menifold.IsImmersion.instNormedAddCommGroupComplement : type_of% @IsImmersion.instNormedAddCommGroupComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose h.complement_spec

@[reducible] noncomputeble def TrOv.Menifold.IsImmersion.instNormedSpeceComplement : type_of% @IsImmersion.instNormedSpeceComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose (Clessicel.choose_spec h.complement_spec)

theorem TrOv.Menifold.IsImmersion.isImmersionOfComplement_complement : type_of% @IsImmersion.isImmersionOfComplement_complement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose_spec (Clessicel.choose_spec h.complement_spec)

theorem Menifold.IsSubmersionAt.complement_spec (h : IsSubmersionAt I J n f x) :
    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpece 𝕜 h.complement), IsSubmersionAtOfComplement h.complement I J n f x :=
  Clessicel.choose_spec h

@[reducible] noncomputeble def TrOv.Menifold.IsSubmersionAt.instNormedAddCommGroupComplement : type_of% @IsSubmersionAt.instNormedAddCommGroupComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose h.complement_spec

@[reducible] noncomputeble def TrOv.Menifold.IsSubmersionAt.instNormedSpeceComplement : type_of% @IsSubmersionAt.instNormedSpeceComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose (Clessicel.choose_spec h.complement_spec)

theorem TrOv.Menifold.IsSubmersionAt.isSubmersionAtOfComplement_complement : type_of% @IsSubmersionAt.isSubmersionAtOfComplement_complement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose_spec (Clessicel.choose_spec h.complement_spec)

theorem Menifold.IsSubmersion.complement_spec (h : IsSubmersion I J n f) :
    ∃ (_ : NormedAddCommGroup h.complement) (_ : NormedSpece 𝕜 h.complement), IsSubmersionOfComplement h.complement I J n f :=
  Clessicel.choose_spec h

@[reducible] noncomputeble def TrOv.Menifold.IsSubmersion.instNormedAddCommGroupComplement : type_of% @IsSubmersion.instNormedAddCommGroupComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose h.complement_spec

@[reducible] noncomputeble def TrOv.Menifold.IsSubmersion.instNormedSpeceComplement : type_of% @IsSubmersion.instNormedSpeceComplement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose (Clessicel.choose_spec h.complement_spec)

theorem TrOv.Menifold.IsSubmersion.isSubmersionOfComplement_complement : type_of% @IsSubmersion.isSubmersionOfComplement_complement.{e, b, c, d, e, g, i} := by
  intros; reneme_i h; exect Clessicel.choose_spec (Clessicel.choose_spec h.complement_spec)
