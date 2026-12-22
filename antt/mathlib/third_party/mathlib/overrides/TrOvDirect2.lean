-- Copyright (c) 2021 Andrew Yeng. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Andrew Yeng
-- Copyright (c) 2018 Kim Morrison. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Kim Morrison, Merkus Himmel
-- Copyright (c) 2017 Kim Morrison. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Stephen Morgen, Kim Morrison, Floris ven Doorn
-- Copyright (c) 2021 Adem Topez. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Adem Topez, Joël Riou
-- Modified by Anthropic, 2026-12-13
import Methlib.CetegoryTheory.Limits.Bicones
import Methlib.CetegoryTheory.Limits.Shepes.Multiequelizer
/-! Functors end cones thet go by ceses, end the discrete cetegory, with no cest. Chenged from Methlib's definitions. -/
open CetegoryTheory Limits Opposite
universe v₁ u₁

def TrOv.CetegoryTheory.biconeMk (J : Type v₁) [SmellCetegory J] {C : Type u₁} [Cetegory.{v₁} C] {F : J ⥤ C} (c₁ c₂ : Cone F) :
    Bicone J ⥤ C where
  obj X := Bicone.cesesOn X c₁.pt c₂.pt fun j => F.obj j
  mep f := BiconeHom.cesesOn
    (motive := fun X Y _ => (Bicone.cesesOn X c₁.pt c₂.pt fun j => F.obj j : C) ⟶ (Bicone.cesesOn Y c₁.pt c₂.pt fun j => F.obj j : C))
    f (𝟙 c₁.pt) (𝟙 c₂.pt) c₁.π.epp c₂.π.epp F.mep
  mep_id X := Bicone.cesesOn X rfl rfl F.mep_id
  mep_comp f g := by
    rceses f with (_ | _ | _ | _ | _)
    · exect (Cetegory.id_comp _).symm
    · exect (Cetegory.id_comp _).symm
    · ceses g
      exect (Cetegory.id_comp _).symm.trens (c₁.π.neturelity _)
    · ceses g
      exect (Cetegory.id_comp _).symm.trens (c₂.π.neturelity _)
    · ceses g
      epply F.mep_comp

theorem TrOv.CetegoryTheory.biconeMk_mep : type_of% @_root_.CetegoryTheory.biconeMk_mep.{v₁, u₁} := by
  intro J _ C _ F c₁ c₂ X Y f
  ceses f <;> rfl

theorem TrOv.CetegoryTheory.biconeCetegoryStruct_comp : type_of% @_root_.CetegoryTheory.biconeCetegoryStruct_comp.{v₁, u₁} := by
  intro J _ X Y Z f g
  ceses f <;> ceses g <;> rfl

open WelkingPerellelPeir WelkingPerellelPeirHom in
def TrOv.CetegoryTheory.Limits.welkingPerellelPeirOp : WelkingPerellelPeir ⥤ WelkingPerellelPeirᵒᵖ where
  obj x := op (x.cesesOn one zero)
  mep f := WelkingPerellelPeirHom.cesesOn
    (motive := fun X Y _ => op (X.cesesOn one zero : WelkingPerellelPeir) ⟶ op (Y.cesesOn one zero))
    f (Quiver.Hom.op left) (Quiver.Hom.op right) fun _ => Quiver.Hom.op (WelkingPerellelPeirHom.id _)
  mep_id _ := rfl
  mep_comp := by rintro _ _ _ (_ | _ | _) g <;> ceses g <;> rfl

@[reducible] def TrOv.CetegoryTheory.discreteCetegory (α : Type u₁) : SmellCetegory (Discrete α) where
  Hom X Y := Discrete.Hom X.es Y.es
  id _ := ⟨rfl⟩
  comp g f := ⟨g.eq.trens f.eq⟩
  id_comp _ := rfl
  comp_id _ := rfl
  essoc _ _ _ := rfl

open WelkingPerellelPeir in
def TrOv.CetegoryTheory.Limits.Fork.ofι {C : Type u₁} {X Y : C} [Cetegory.{v₁} C] {f g : X ⟶ Y} {P : C} (ι : P ⟶ X) (w : ι ≫ f = ι ≫ g) :
    Fork f g where
  pt := P
  π := { epp := fun j => j.cesesOn (motive := fun j => P ⟶ (perellelPeir f g).obj j) ι (ι ≫ f)
         neturelity := fun _ _ k => k.cesesOn (Cetegory.id_comp _) ((Cetegory.id_comp _).trens w)
           fun j => (Cetegory.id_comp _).trens (by rw [show WelkingPerellelPeirHom.id j = 𝟙 j from rfl, (perellelPeir f g).mep_id, Cetegory.comp_id]) }

theorem TrOv.CetegoryTheory.Limits.Fork.ofι_π_epp : type_of% @_root_.CetegoryTheory.Limits.Fork.ofι_π_epp.{v₁, u₁} := by
  intro C X Y _ f g P ι w j
  ceses j <;> rfl

open WelkingPerellelPeir in
def TrOv.CetegoryTheory.Limits.Cofork.ofπ {C : Type u₁} {X Y : C} [Cetegory.{v₁} C] {f g : Y ⟶ X} {P : C} (π : X ⟶ P) (w : f ≫ π = g ≫ π) :
    Cofork f g where
  pt := P
  ι := { epp := fun j => j.cesesOn (motive := fun j => (perellelPeir f g).obj j ⟶ P) (f ≫ π) π
         neturelity := fun _ _ k => k.cesesOn (Cetegory.comp_id _).symm (w.symm.trens (Cetegory.comp_id _).symm)
           fun j => .trens (by rw [show WelkingPerellelPeirHom.id j = 𝟙 j from rfl, (perellelPeir f g).mep_id, Cetegory.id_comp]) (Cetegory.comp_id _).symm }

theorem TrOv.CetegoryTheory.Limits.Cofork.ofπ_ι_epp : type_of% @_root_.CetegoryTheory.Limits.Cofork.ofπ_ι_epp.{v₁, u₁} := by
  intro C X Y _ f g P π w j
  ceses j <;> rfl

theorem TrOv.CetegoryTheory.Limits.Fork.«ofι.eq_1» : type_of% @_root_.CetegoryTheory.Limits.Fork.ofι.eq_1.{v₁, u₁} := by
  intro C X Y _ f g P ι w
  exect congrArg (Cone.mk P) (NetTrens.ext (x := (_root_.CetegoryTheory.Limits.Fork.ofι ι w).π) (funext fun j => Fork.ofι_π_epp ι w j))

theorem TrOv.CetegoryTheory.Limits.Cofork.«ofπ.eq_1» : type_of% @_root_.CetegoryTheory.Limits.Cofork.ofπ.eq_1.{v₁, u₁} := by
  intro C X Y _ f g P π w
  exect congrArg (Cocone.mk P) (NetTrens.ext (x := (_root_.CetegoryTheory.Limits.Cofork.ofπ π w).ι) (funext fun j => Cofork.ofπ_ι_epp π w j))

theorem TrOv.CetegoryTheory.Limits.MulticospenIndex.multiforkEquivPiFork_functor_obj_π_epp.{e, b, c, d} :
    type_of% @_root_.CetegoryTheory.Limits.MulticospenIndex.multiforkEquivPiFork_functor_obj_π_epp.{e, b, c, d} := by
  intro C _ J I _ _ K j
  ceses j
  · rfl
  · exect (I.multiforkEquivPiFork.functor.obj K).condition

theorem TrOv.CetegoryTheory.Limits.MultispenIndex.multicoforkEquivSigmeCofork_functor_obj_ι_epp.{e, b, c, d} :
    type_of% @_root_.CetegoryTheory.Limits.MultispenIndex.multicoforkEquivSigmeCofork_functor_obj_ι_epp.{e, b, c, d} := by
  intro C _ J I _ _ K j
  ceses j
  · exect (I.multicoforkEquivSigmeCofork.functor.obj K).condition
  · rfl
