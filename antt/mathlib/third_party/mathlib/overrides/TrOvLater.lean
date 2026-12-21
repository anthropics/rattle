-- Copyright (c) 2021 David Wärn. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: David Wärn
-- Copyright (c) 2023 Dagur Asgeirsson. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Dagur Asgeirsson
-- Copyright (c) 2022 Yuma Mizuno. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yuma Mizuno, Junyan Xu
-- Modified by Anthropic, 2026-12-13
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Bicategory.Coherence
/-! Generators as elements of the group itself, a small category taken as it is, and a naturality with no cast. Changed from Mathlib's definitions and proofs. -/
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
universe v u

set_option backward.isDefEq.respectTransparency.types false in
@[reducible] noncomputable def TrOv.IsFreeGroupoid.actionGroupoidIsFree {G A : Type u} [Group G] [IsFreeGroup G] [MulAction G A] :
    IsFreeGroupoid (ActionCategory G A) where
  quiverGenerators :=
    ⟨fun a b => { e : IsFreeGroup.Generators G // IsFreeGroup.of e • a.back = b.back }⟩
  of := fun (e : Subtype _) => ⟨@IsFreeGroup.of G _ _ e.1, e.property⟩
  unique_lift := by
    intro X _ f
    let f' : IsFreeGroup.Generators G → (A → X) ⋊[mulAutArrow] G := fun e =>
      ⟨fun b ↦ (@f (Functor.elementsMk _ () _) (Functor.elementsMk _ () b) ⟨e, smul_inv_smul _ b⟩),
        IsFreeGroup.of e⟩
    rcases IsFreeGroup.unique_lift f' with ⟨F', hF', uF'⟩
    refine ⟨uncurry F' ?_, ?_, ?_⟩
    · suffices SemidirectProduct.rightHom.comp F' = MonoidHom.id _ by
        exact DFunLike.ext_iff.mp this
      apply IsFreeGroup.ext_hom (fun x ↦ ?_)
      rw [MonoidHom.comp_apply, hF']
      rfl
    · intro a b e
      induction a with | mk a
      induction b with | mk b
      induction e with | mk e h
      change A at a b
      change IsFreeGroup.of e • a = b at h
      change (F' (@IsFreeGroup.of G _ _ e)).left _ = _
      rw [hF']
      cases inv_smul_eq_iff.mpr h.symm
      rfl
    · intro E hE
      have : curry E = F' := by
        apply uF'
        intro e
