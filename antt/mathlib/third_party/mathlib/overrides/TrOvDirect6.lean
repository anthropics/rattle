











      associativity := fun (X Y Z : C) ↦ show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ by simp
      left_unitality := fun (X : C) ↦ show (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom by simp
      right_unitality := fun (X : C) ↦ show (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom by simp }
      μIso := fun X Y ↦ Iso.refl (tensorObj (C := C) X Y)
      μIso_hom_natural_left := fun {X Y : C} (f : X ⟶ Y) (Z : C) ↦ show f ▷ Z ≫ 𝟙 (Y ⊗ Z) = 𝟙 (X ⊗ Z) ≫ f ▷ Z by simp
      μIso_hom_natural_right := fun {X Y : C} (Z : C) (f : X ⟶ Y) ↦ show Z ◁ f ≫ 𝟙 (Z ⊗ Y) = 𝟙 (Z ⊗ X) ≫ Z ◁ f by simp
    (endMonoidalStarFunctor C).Monoidal :=
    Bicategory (EnrichedCat.{w, v, u} V) where
    Bicategory (MonoidalSingleObj C) where
    { εIso := Iso.refl (𝟙_ C)
  @Iso.mk _ (homCategory C a b) X Y (ofHom e.hom) (ofHom e.inv) e.hom_inv_id e.inv_hom_id
  associator := EnrichedCat.associator
  associator P Q R := P.associator Q R
  associator X Y Z := ofIso (@associator C _ _ X Y Z)
  comp F G := EnrichedFunctor.comp V F G
  comp P Q := P.comp Q
  comp X Y := tensorObj X Y
  comp_whiskerLeft X Y _ _ f := congrArg ofHom (tensor_whiskerLeft (C := C) X Y (toHom f))
  comp_whiskerRight := EnrichedCat.comp_whiskerRight
  comp_whiskerRight f g Z := congrArg ofHom (MonoidalCategory.comp_whiskerRight (C := C) (toHom f) (toHom g) Z)
  Functor.CoreMonoidal.toMonoidal
  Hom _ _ := C
  Hom C D := EnrichedFunctor V C D
  Hom X Y := Profunctor.{u} X Y
  homCategory := MonoidalSingleObj.homCategory C
  homCategory _ _ := EnrichedFunctor.category
  homCategory X Y := Functor.category (C := X) (D := Yᵒᵖ ⥤ Type u)
  id _ := 𝟙_ C
  id C := EnrichedFunctor.id V C
  id X := .id
  id_whiskerLeft f := congrArg ofHom (MonoidalCategory.id_whiskerLeft (C := C) (toHom f))
  id_whiskerRight X Y := congrArg ofHom (MonoidalCategory.id_whiskerRight (C := C) X Y)
  leftUnitor := EnrichedCat.leftUnitor
  leftUnitor P := P.leftUnitor
  leftUnitor X := ofIso (@leftUnitor C _ _ X)
  pentagon W X Y Z := congrArg (ofHom (C := C)) (MonoidalCategory.pentagon (C := C) W X Y Z)
  rightUnitor := EnrichedCat.rightUnitor
  rightUnitor P := P.rightUnitor
  rightUnitor X := ofIso (@rightUnitor C _ _ X)
  toCategoryStruct := categoryStruct C
  triangle X Y := congrArg (ofHom (C := C)) (MonoidalCategory.triangle (C := C) X Y)
  whisker_assoc X _ _ f Z := congrArg ofHom (MonoidalCategory.whisker_assoc (C := C) X (toHom f) Z)
  whisker_exchange := EnrichedCat.whisker_exchange
  whisker_exchange f g := congrArg (ofHom (C := C)) (MonoidalCategory.whisker_exchange (C := C) (toHom f) (toHom g))
  whiskerLeft F G H := EnrichedCat.whiskerLeft F
  whiskerLeft X _ _ f := ofHom (@whiskerLeft C _ _ X _ _ (toHom f))
  whiskerLeft {_ _ _} P {_ _} f := P.whiskerLeft f
  whiskerLeft_comp X _ _ _ f g := congrArg ofHom (MonoidalCategory.whiskerLeft_comp (C := C) X (toHom f) (toHom g))
  whiskerLeft_id X Y := congrArg ofHom (MonoidalCategory.whiskerLeft_id (C := C) X Y)
  whiskerRight := EnrichedCat.whiskerRight
  whiskerRight f R := Profunctor.whiskerRight R f
  whiskerRight f Z := ofHom (@whiskerRight C _ _ _ _ (toHom f) Z)
  whiskerRight_comp f Y Z := congrArg ofHom (whiskerRight_tensor (C := C) (toHom f) Y Z)
  whiskerRight_id f := congrArg ofHom (MonoidalCategory.whiskerRight_id (C := C) (toHom f))
-- Authors: Dagur Asgeirsson
-- Authors: Jakob von Raumer
-- Authors: Kim Morrison
-- Copyright (c) 2022 Kim Morrison. All rights reserved.
-- Copyright (c) 2025 Jakob von Raumer. All rights reserved.
-- Copyright (c) 2026 Dagur Asgeirsson. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Three bicategories of Mathlib, changed: the categories of their morphisms are named. -/
/-- `C` as the category of these morphisms. -/
/-- A 2-morphism as a morphism of `C`. -/
/-- A morphism of `C` as a 2-morphism. -/
/-- An isomorphism of `C` as a 2-isomorphism. -/
/-- The objects of `C` as the morphisms of the one object. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.categoryStruct : CategoryStruct (MonoidalSingleObj C) where
@[reducible] def CategoryTheory.MonoidalSingleObj.homCategory (a b : MonoidalSingleObj C) : Category ((categoryStruct C).toQuiver.Hom a b) := i
@[reducible] def CategoryTheory.MonoidalSingleObj.ofHom (f : @Quiver.Hom C _ X Y) : @Quiver.Hom _ (homCategory C a b).toQuiver X Y := f
@[reducible] def CategoryTheory.MonoidalSingleObj.ofIso (e : @Iso C _ X Y) : @Iso _ (homCategory C a b) X Y :=
@[reducible] def CategoryTheory.MonoidalSingleObj.toHom (f : @Quiver.Hom _ (homCategory C a b).toQuiver X Y) : @Quiver.Hom C _ X Y := f
@[reducible] def TrOv.CategoryTheory.EnrichedCat.bicategory {V : Type v} [Category.{w} V] [MonoidalCategory V] :
@[reducible] def TrOv.CategoryTheory.instBicategoryMonoidalSingleObj (C : Type u) [Category.{v} C] [MonoidalCategory C] :
@[reducible] def TrOv.CategoryTheory.MonoidalSingleObj.instMonoidalEndMonoidalStarEndMonoidalStarFunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] :
@[reducible] noncomputable def TrOv.CategoryTheory.ProfCat.bicategory : Bicategory ProfCat.{u, u} where
end
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Enriched.EnrichedCat
import Mathlib.CategoryTheory.Profunctor.Bicategory
open CategoryTheory MonoidalCategory
open EnrichedCat in
open MonoidalSingleObj
open MonoidalSingleObj in
open Profunctor in
section
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
universe w v u
variable (C : Type u) [i : Category.{v} C] [MonoidalCategory C]
variable {C} {a b : MonoidalSingleObj C} {X Y : @Quiver.Hom _ (categoryStruct C).toQuiver a b}
