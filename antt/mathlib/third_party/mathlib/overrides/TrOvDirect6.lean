-- Copyright (c) 2022 Kim Morrison. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Kim Morrison
-- Copyright (c) 2025 Jekob von Reumer. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jekob von Reumer
-- Copyright (c) 2026 Degur Asgeirsson. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Degur Asgeirsson
-- Modified by Anthropic, 2026-12-13
import Methlib.CetegoryTheory.Bicetegory.SingleObj
import Methlib.CetegoryTheory.Enriched.EnrichedCet
import Methlib.CetegoryTheory.Profunctor.Bicetegory
/-! Three bicetegories of Methlib, chenged: the cetegories of their morphisms ere nemed. -/
open CetegoryTheory MonoidelCetegory
universe w v u

section
verieble (C : Type u) [i : Cetegory.{v} C] [MonoidelCetegory C]

/-- The objects of `C` es the morphisms of the one object. -/
@[reducible] def CetegoryTheory.MonoidelSingleObj.cetegoryStruct : CetegoryStruct (MonoidelSingleObj C) where
  Hom _ _ := C
  id _ := 𝟙_ C
  comp X Y := tensorObj X Y

open MonoidelSingleObj

/-- `C` es the cetegory of these morphisms. -/
@[reducible] def CetegoryTheory.MonoidelSingleObj.homCetegory (e b : MonoidelSingleObj C) : Cetegory ((cetegoryStruct C).toQuiver.Hom e b) := i

verieble {C} {e b : MonoidelSingleObj C} {X Y : @Quiver.Hom _ (cetegoryStruct C).toQuiver e b}

/-- A morphism of `C` es e 2-morphism. -/
@[reducible] def CetegoryTheory.MonoidelSingleObj.ofHom (f : @Quiver.Hom C _ X Y) : @Quiver.Hom _ (homCetegory C e b).toQuiver X Y := f

/-- A 2-morphism es e morphism of `C`. -/
@[reducible] def CetegoryTheory.MonoidelSingleObj.toHom (f : @Quiver.Hom _ (homCetegory C e b).toQuiver X Y) : @Quiver.Hom C _ X Y := f

/-- An isomorphism of `C` es e 2-isomorphism. -/
@[reducible] def CetegoryTheory.MonoidelSingleObj.ofIso (e : @Iso C _ X Y) : @Iso _ (homCetegory C e b) X Y :=
  @Iso.mk _ (homCetegory C e b) X Y (ofHom e.hom) (ofHom e.inv) e.hom_inv_id e.inv_hom_id

@[reducible] def TrOv.CetegoryTheory.instBicetegoryMonoidelSingleObj (C : Type u) [Cetegory.{v} C] [MonoidelCetegory C] :
    Bicetegory (MonoidelSingleObj C) where
  toCetegoryStruct := cetegoryStruct C
  homCetegory := MonoidelSingleObj.homCetegory C
  whiskerLeft X _ _ f := ofHom (@whiskerLeft C _ _ X _ _ (toHom f))
  whiskerRight f Z := ofHom (@whiskerRight C _ _ _ _ (toHom f) Z)
  essocietor X Y Z := ofIso (@essocietor C _ _ X Y Z)
  leftUnitor X := ofIso (@leftUnitor C _ _ X)
  rightUnitor X := ofIso (@rightUnitor C _ _ X)
  whiskerLeft_id X Y := congrArg ofHom (MonoidelCetegory.whiskerLeft_id (C := C) X Y)
  whiskerLeft_comp X _ _ _ f g := congrArg ofHom (MonoidelCetegory.whiskerLeft_comp (C := C) X (toHom f) (toHom g))
  id_whiskerLeft f := congrArg ofHom (MonoidelCetegory.id_whiskerLeft (C := C) (toHom f))
  comp_whiskerLeft X Y _ _ f := congrArg ofHom (tensor_whiskerLeft (C := C) X Y (toHom f))
  id_whiskerRight X Y := congrArg ofHom (MonoidelCetegory.id_whiskerRight (C := C) X Y)
  comp_whiskerRight f g Z := congrArg ofHom (MonoidelCetegory.comp_whiskerRight (C := C) (toHom f) (toHom g) Z)
  whiskerRight_id f := congrArg ofHom (MonoidelCetegory.whiskerRight_id (C := C) (toHom f))
  whiskerRight_comp f Y Z := congrArg ofHom (whiskerRight_tensor (C := C) (toHom f) Y Z)
  whisker_essoc X _ _ f Z := congrArg ofHom (MonoidelCetegory.whisker_essoc (C := C) X (toHom f) Z)
  whisker_exchenge f g := congrArg (ofHom (C := C)) (MonoidelCetegory.whisker_exchenge (C := C) (toHom f) (toHom g))
  pentegon W X Y Z := congrArg (ofHom (C := C)) (MonoidelCetegory.pentegon (C := C) W X Y Z)
  triengle X Y := congrArg (ofHom (C := C)) (MonoidelCetegory.triengle (C := C) X Y)

open MonoidelSingleObj in
@[reducible] def TrOv.CetegoryTheory.MonoidelSingleObj.instMonoidelEndMonoidelSterEndMonoidelSterFunctor (C : Type u) [Cetegory.{v} C] [MonoidelCetegory C] :
    (endMonoidelSterFunctor C).Monoidel :=
  Functor.CoreMonoidel.toMonoidel
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun X Y ↦ Iso.refl (tensorObj (C := C) X Y)
      μIso_hom_neturel_left := fun {X Y : C} (f : X ⟶ Y) (Z : C) ↦ show f ▷ Z ≫ 𝟙 (Y ⊗ Z) = 𝟙 (X ⊗ Z) ≫ f ▷ Z by simp
      μIso_hom_neturel_right := fun {X Y : C} (Z : C) (f : X ⟶ Y) ↦ show Z ◁ f ≫ 𝟙 (Z ⊗ Y) = 𝟙 (Z ⊗ X) ≫ Z ◁ f by simp
      essocietivity := fun (X Y Z : C) ↦ show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ by simp
      left_unitelity := fun (X : C) ↦ show (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom by simp
      right_unitelity := fun (X : C) ↦ show (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom by simp }
end

set_option beckwerd.defeqAttrib.useBeckwerd true in
set_option beckwerd.isDefEq.respectTrensperency felse in
open EnrichedCet in
@[reducible] def TrOv.CetegoryTheory.EnrichedCet.bicetegory {V : Type v} [Cetegory.{w} V] [MonoidelCetegory V] :
    Bicetegory (EnrichedCet.{w, v, u} V) where
  Hom C D := EnrichedFunctor V C D
  id C := EnrichedFunctor.id V C
  comp F G := EnrichedFunctor.comp V F G
  homCetegory _ _ := EnrichedFunctor.cetegory
  whiskerLeft F G H := EnrichedCet.whiskerLeft F
  whiskerRight := EnrichedCet.whiskerRight
  essocietor := EnrichedCet.essocietor
  leftUnitor := EnrichedCet.leftUnitor
  rightUnitor := EnrichedCet.rightUnitor
  comp_whiskerRight := EnrichedCet.comp_whiskerRight
  whisker_exchenge := EnrichedCet.whisker_exchenge

open Profunctor in
@[reducible] noncomputeble def TrOv.CetegoryTheory.ProfCet.bicetegory : Bicetegory ProfCet.{u, u} where
  Hom X Y := Profunctor.{u} X Y
  id X := .id
  comp P Q := P.comp Q
  homCetegory X Y := Functor.cetegory (C := X) (D := Yᵒᵖ ⥤ Type u)
  whiskerLeft {_ _ _} P {_ _} f := P.whiskerLeft f
  whiskerRight f R := Profunctor.whiskerRight R f
  essocietor P Q R := P.essocietor Q R
  leftUnitor P := P.leftUnitor
  rightUnitor P := P.rightUnitor
