-- Copyright (c) 2022 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison
-- Copyright (c) 2025 Jakob von Raumer. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jakob von Raumer
-- Copyright (c) 2026 Dagur Asgeirsson. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Dagur Asgeirsson
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Enriched.EnrichedCat
import Mathlib.CategoryTheory.Profunctor.Bicategory
/-! Three bicategories of Mathlib, changed: the categories of their morphisms are named. -/
open CategoryTheory MonoidalCategory
universe w v u

section
variable (C : Type u) [i : Category.{v} C] [MonoidalCategory C]

/-- The objects of `C` as the morphisms of the one object. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.categoryStruct : CategoryStruct (MonoidalSingleObj C) where
  Hom _ _ := C
  id _ := 𝟙_ C
  comp X Y := tensorObj X Y

open MonoidalSingleObj

/-- `C` as the category of these morphisms. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.homCategory (a b : MonoidalSingleObj C) : Category ((categoryStruct C).toQuiver.Hom a b) := i

variable {C} {a b : MonoidalSingleObj C} {X Y : @Quiver.Hom _ (categoryStruct C).toQuiver a b}

/-- A morphism of `C` as a 2-morphism. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.ofHom (f : @Quiver.Hom C _ X Y) : @Quiver.Hom _ (homCategory C a b).toQuiver X Y := f

/-- A 2-morphism as a morphism of `C`. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.toHom (f : @Quiver.Hom _ (homCategory C a b).toQuiver X Y) : @Quiver.Hom C _ X Y := f

/-- An isomorphism of `C` as a 2-isomorphism. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.ofIso (e : @Iso C _ X Y) : @Iso _ (homCategory C a b) X Y :=
  @Iso.mk _ (homCategory C a b) X Y (ofHom e.hom) (ofHom e.inv) e.hom_inv_id e.inv_hom_id

@[reducible] def TrOv.CategoryTheory.instBicategoryMonoidalSingleObj (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Bicategory (MonoidalSingleObj C) where
  toCategoryStruct := categoryStruct C
  homCategory := MonoidalSingleObj.homCategory C
  whiskerLeft X _ _ f := ofHom (@whiskerLeft C _ _ X _ _ (toHom f))
  whiskerRight f Z := ofHom (@whiskerRight C _ _ _ _ (toHom f) Z)
  associator X Y Z := ofIso (@associator C _ _ X Y Z)
  leftUnitor X := ofIso (@leftUnitor C _ _ X)
  rightUnitor X := ofIso (@rightUnitor C _ _ X)
  whiskerLeft_id X Y := congrArg ofHom (MonoidalCategory.whiskerLeft_id (C := C) X Y)
