



          rfl
        (preinclusion B).map₂ (eqToHom (Discrete.ext (normalizeAux_congr p η))) := by
        apply uF'
        apply Unit.ext
        exact DFunLike.ext_iff.mp this
        ext
        intro e
        intros
        IsFreeGroup.of e⟩
        rfl
        simp only [← this, uncurry_map, curry_apply_left, coe_back, homOfPair_hom]
        · convert! hE _ _ _
        · rfl
      (normalizeIso p f).hom ≫
      (preinclusion B).map₂ η = eqToHom (congr_arg _ (Discrete.ext (Discrete.eq_of_hom η))) := preinclusion_map₂
      apply Functor.hext
      apply IsFreeGroup.ext_hom (fun x ↦ ?_)
      cases inv_smul_eq_iff.mpr h.symm
      change (F' (@IsFreeGroup.of G _ _ e)).left _ = _
      change A at a b
      change IsFreeGroup.of e • a = b at h
      have : curry E = F' := by
      induction a with | mk a
      induction b with | mk b
      induction e with | mk e h
      rfl
      rfl
      rw [hF']
      rw [MonoidHom.comp_apply, hF']
      · intro
      · refine ActionCategory.cases ?_
      ⟨fun b ↦ (@f (Functor.elementsMk _ () _) (Functor.elementsMk _ () b) ⟨e, smul_inv_smul _ b⟩),
    (preinclusion B).map ⟨p⟩ ◁ η ≫ (normalizeIso p g).hom =
    dsimp
    dsimp
    dsimp at this; simp [this]
    have := dcongr_arg (fun x => (normalizeIso x h).hom) (normalizeAux_congr p (Quot.mk _ η'))
    intro X _ f
    IsFreeGroupoid (ActionCategory G A) where
    let f' : IsFreeGroup.Generators G → (A → X) ⋊[mulAutArrow] G := fun e =>
    rcases IsFreeGroup.unique_lift f' with ⟨F', hF', uF'⟩
    refine ⟨uncurry F' ?_, ?_, ?_⟩
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ih, comp_whiskerRight]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, ih]
    simp
    simp
    simp only [mk_vcomp, whiskerLeft_comp]
    slice_lhs 1 2 => rw [ihf]
    slice_lhs 2 3 => rw [ihg]
    SmallCategory (CountableCategory.HomAsType α) :=
    · intro a b e
    · intro E hE
    · suffices SemidirectProduct.rightHom.comp F' = MonoidHom.id _ by
    ⟨fun a b => { e : IsFreeGroup.Generators G // IsFreeGroup.of e • a.back = b.back }⟩
  have pm : ∀ {a b : B} (f g : Discrete (Path.{v} a b)) (η : f ⟶ g),
  induction η' with
  of := fun (e : Subtype _) => ⟨@IsFreeGroup.of G _ _ e.1, e.property⟩
  quiverGenerators :=
  rcases η with ⟨η'⟩; clear η pm
  rw [pm]
  ShrinkHoms.instCategory (CountableCategory.ObjAsType α)
  unique_lift := by
  | _ => simp
  | id => simp
  | vcomp η θ ihf ihg =>
  | whisker_left _ _ ih =>
  | whisker_right h η' ih =>
-- Authors: Dagur Asgeirsson
-- Authors: David Wärn
-- Authors: Yuma Mizuno, Junyan Xu
-- Copyright (c) 2021 David Wärn. All rights reserved.
-- Copyright (c) 2022 Yuma Mizuno. All rights reserved.
-- Copyright (c) 2023 Dagur Asgeirsson. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Generators as elements of the group itself, a small category taken as it is, and a naturality with no cast. Changed from Mathlib's definitions and proofs. -/
@[reducible] noncomputable def TrOv.CategoryTheory.CountableCategory.instSmallCategoryHomAsType (α : Type u) [Category.{v} α] [CountableCategory α] :
@[reducible] noncomputable def TrOv.IsFreeGroupoid.actionGroupoidIsFree {G A : Type u} [Group G] [IsFreeGroup G] [MulAction G A] :
attribute [local instance] homCategory'
end CategoryTheory.FreeBicategory
import Mathlib.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Countable
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
namespace CategoryTheory.FreeBicategory
open Bicategory Category Quiver.Path
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.TrOv.CategoryTheory.FreeBicategory.normalize_naturality {a b c : B} (p : Path a b) {f g : Hom b c} (η : f ⟶ g) :
universe v u
variable {B : Type u} [Quiver.{v} B]
