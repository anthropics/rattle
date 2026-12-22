












           fun j => (Category.id_comp _).trans (by rw [show WalkingParallelPairHom.id j = 𝟙 j from rfl, (parallelPair f g).map_id, Category.comp_id]) }
           fun j => .trans (by rw [show WalkingParallelPairHom.id j = 𝟙 j from rfl, (parallelPair f g).map_id, Category.id_comp]) (Category.comp_id _).symm }
         naturality := fun _ _ k => k.casesOn (Category.comp_id _).symm (w.symm.trans (Category.comp_id _).symm)
         naturality := fun _ _ k => k.casesOn (Category.id_comp _) ((Category.id_comp _).trans w)
      apply F.map_comp
      exact (Category.id_comp _).symm.trans (c₁.π.naturality _)
      exact (Category.id_comp _).symm.trans (c₂.π.naturality _)
    (motive := fun X Y _ => (Bicone.casesOn X c₁.pt c₂.pt fun j => F.obj j : C) ⟶ (Bicone.casesOn Y c₁.pt c₂.pt fun j => F.obj j : C))
    (motive := fun X Y _ => op (X.casesOn one zero : WalkingParallelPair) ⟶ op (Y.casesOn one zero))
    Bicone J ⥤ C where
    Cofork f g where
    f (Quiver.Hom.op left) (Quiver.Hom.op right) fun _ => Quiver.Hom.op (WalkingParallelPairHom.id _)
    f (𝟙 c₁.pt) (𝟙 c₂.pt) c₁.π.app c₂.π.app F.map
    Fork f g where
    rcases f with (_ | _ | _ | _ | _)
    type_of% @_root_.CategoryTheory.Limits.MulticospanIndex.multiforkEquivPiFork_functor_obj_π_app.{a, b, c, d} := by
    type_of% @_root_.CategoryTheory.Limits.MultispanIndex.multicoforkEquivSigmaCofork_functor_obj_ι_app.{a, b, c, d} := by
    · cases g
    · cases g
    · cases g
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
  assoc _ _ _ := rfl
  cases f <;> cases g <;> rfl
  cases f <;> rfl
  cases j
  cases j
  cases j <;> rfl
  cases j <;> rfl
  comp g f := ⟨g.eq.trans f.eq⟩
  comp_id _ := rfl
  exact congrArg (Cocone.mk P) (NatTrans.ext (x := (_root_.CategoryTheory.Limits.Cofork.ofπ π w).ι) (funext fun j => Cofork.ofπ_ι_app π w j))
  exact congrArg (Cone.mk P) (NatTrans.ext (x := (_root_.CategoryTheory.Limits.Fork.ofι ι w).π) (funext fun j => Fork.ofι_π_app ι w j))
  Hom X Y := Discrete.Hom X.as Y.as
  id _ := ⟨rfl⟩
  id_comp _ := rfl
  intro C _ J I _ _ K j
  intro C _ J I _ _ K j
  intro C X Y _ f g P ι w
  intro C X Y _ f g P ι w j
  intro C X Y _ f g P π w
  intro C X Y _ f g P π w j
  intro J _ C _ F c₁ c₂ X Y f
  intro J _ X Y Z f g
  map f := BiconeHom.casesOn
  map f := WalkingParallelPairHom.casesOn
  map_comp := by rintro _ _ _ (_ | _ | _) g <;> cases g <;> rfl
  map_comp f g := by
  map_id _ := rfl
  map_id X := Bicone.casesOn X rfl rfl F.map_id
  obj X := Bicone.casesOn X c₁.pt c₂.pt fun j => F.obj j
  obj x := op (x.casesOn one zero)
  pt := P
  pt := P
  · exact (I.multicoforkEquivSigmaCofork.functor.obj K).condition
  · exact (I.multiforkEquivPiFork.functor.obj K).condition
  · rfl
  · rfl
  ι := { app := fun j => j.casesOn (motive := fun j => (parallelPair f g).obj j ⟶ P) (f ≫ π) π
  π := { app := fun j => j.casesOn (motive := fun j => P ⟶ (parallelPair f g).obj j) ι (ι ≫ f)
-- Authors: Adam Topaz, Joël Riou
-- Authors: Andrew Yang
-- Authors: Kim Morrison, Markus Himmel
-- Authors: Stephen Morgan, Kim Morrison, Floris van Doorn
-- Copyright (c) 2017 Kim Morrison. All rights reserved.
-- Copyright (c) 2018 Kim Morrison. All rights reserved.
-- Copyright (c) 2021 Adam Topaz. All rights reserved.
-- Copyright (c) 2021 Andrew Yang. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Functors and cones that go by cases, and the discrete category, with no cast. Changed from Mathlib's definitions. -/
@[reducible] def TrOv.CategoryTheory.discreteCategory (α : Type u₁) : SmallCategory (Discrete α) where
def TrOv.CategoryTheory.biconeMk (J : Type v₁) [SmallCategory J] {C : Type u₁} [Category.{v₁} C] {F : J ⥤ C} (c₁ c₂ : Cone F) :
def TrOv.CategoryTheory.Limits.Cofork.ofπ {C : Type u₁} {X Y : C} [Category.{v₁} C] {f g : Y ⟶ X} {P : C} (π : X ⟶ P) (w : f ≫ π = g ≫ π) :
def TrOv.CategoryTheory.Limits.Fork.ofι {C : Type u₁} {X Y : C} [Category.{v₁} C] {f g : X ⟶ Y} {P : C} (ι : P ⟶ X) (w : ι ≫ f = ι ≫ g) :
def TrOv.CategoryTheory.Limits.walkingParallelPairOp : WalkingParallelPair ⥤ WalkingParallelPairᵒᵖ where
import Mathlib.CategoryTheory.Limits.Bicones
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
open CategoryTheory Limits Opposite
open WalkingParallelPair in
open WalkingParallelPair in
open WalkingParallelPair WalkingParallelPairHom in
theorem TrOv.CategoryTheory.biconeCategoryStruct_comp : type_of% @_root_.CategoryTheory.biconeCategoryStruct_comp.{v₁, u₁} := by
theorem TrOv.CategoryTheory.biconeMk_map : type_of% @_root_.CategoryTheory.biconeMk_map.{v₁, u₁} := by
theorem TrOv.CategoryTheory.Limits.Cofork.ofπ_ι_app : type_of% @_root_.CategoryTheory.Limits.Cofork.ofπ_ι_app.{v₁, u₁} := by
theorem TrOv.CategoryTheory.Limits.Cofork.«ofπ.eq_1» : type_of% @_root_.CategoryTheory.Limits.Cofork.ofπ.eq_1.{v₁, u₁} := by
theorem TrOv.CategoryTheory.Limits.Fork.ofι_π_app : type_of% @_root_.CategoryTheory.Limits.Fork.ofι_π_app.{v₁, u₁} := by
theorem TrOv.CategoryTheory.Limits.Fork.«ofι.eq_1» : type_of% @_root_.CategoryTheory.Limits.Fork.ofι.eq_1.{v₁, u₁} := by
theorem TrOv.CategoryTheory.Limits.MulticospanIndex.multiforkEquivPiFork_functor_obj_π_app.{a, b, c, d} :
theorem TrOv.CategoryTheory.Limits.MultispanIndex.multicoforkEquivSigmaCofork_functor_obj_ι_app.{a, b, c, d} :
universe v₁ u₁
