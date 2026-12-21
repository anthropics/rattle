-- Copyright (c) 2021 Andrew Yang. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Andrew Yang
-- Copyright (c) 2018 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison, Markus Himmel
-- Copyright (c) 2017 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Stephen Morgan, Kim Morrison, Floris van Doorn
-- Copyright (c) 2021 Adam Topaz. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Adam Topaz, Joël Riou
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Limits.Bicones
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
/-! Functors and cones that go by cases, and the discrete category, with no cast. Changed from Mathlib's definitions. -/
open CategoryTheory Limits Opposite
universe v₁ u₁

def TrOv.CategoryTheory.biconeMk (J : Type v₁) [SmallCategory J] {C : Type u₁} [Category.{v₁} C] {F : J ⥤ C} (c₁ c₂ : Cone F) :
    Bicone J ⥤ C where
  obj X := Bicone.casesOn X c₁.pt c₂.pt fun j => F.obj j
  map f := BiconeHom.casesOn
    (motive := fun X Y _ => (Bicone.casesOn X c₁.pt c₂.pt fun j => F.obj j : C) ⟶ (Bicone.casesOn Y c₁.pt c₂.pt fun j => F.obj j : C))
    f (𝟙 c₁.pt) (𝟙 c₂.pt) c₁.π.app c₂.π.app F.map
  map_id X := Bicone.casesOn X rfl rfl F.map_id
  map_comp f g := by
    rcases f with (_ | _ | _ | _ | _)
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · cases g
      exact (Category.id_comp _).symm.trans (c₁.π.naturality _)
    · cases g
      exact (Category.id_comp _).symm.trans (c₂.π.naturality _)
    · cases g
      apply F.map_comp

theorem TrOv.CategoryTheory.biconeMk_map : type_of% @_root_.CategoryTheory.biconeMk_map.{v₁, u₁} := by
  intro J _ C _ F c₁ c₂ X Y f
  cases f <;> rfl

theorem TrOv.CategoryTheory.biconeCategoryStruct_comp : type_of% @_root_.CategoryTheory.biconeCategoryStruct_comp.{v₁, u₁} := by
  intro J _ X Y Z f g
  cases f <;> cases g <;> rfl

open WalkingParallelPair WalkingParallelPairHom in
def TrOv.CategoryTheory.Limits.walkingParallelPairOp : WalkingParallelPair ⥤ WalkingParallelPairᵒᵖ where
  obj x := op (x.casesOn one zero)
  map f := WalkingParallelPairHom.casesOn
    (motive := fun X Y _ => op (X.casesOn one zero : WalkingParallelPair) ⟶ op (Y.casesOn one zero))
    f (Quiver.Hom.op left) (Quiver.Hom.op right) fun _ => Quiver.Hom.op (WalkingParallelPairHom.id _)
  map_id _ := rfl
  map_comp := by rintro _ _ _ (_ | _ | _) g <;> cases g <;> rfl

