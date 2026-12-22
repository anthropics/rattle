
    (fun _ _ η θ => η ≫ θ)
    (fun f => (λ_ (liftHom F f)).hom)
    (fun f => (λ_ (liftHom F f)).inv)
    (fun f => (ρ_ (liftHom F f)).hom)
    (fun f => (ρ_ (liftHom F f)).inv)
    (fun f => 𝟙 (liftHom F f))
    (fun f _ _ _ η => liftHom F f ◁ η)
    (fun f g h => (α_ (liftHom F f) (liftHom F g) (liftHom F h)).hom)
    (fun f g h => (α_ (liftHom F f) (liftHom F g) (liftHom F h)).inv)
    (fun h _ η => η ▷ liftHom F h)
    {a b : FreeBicategory B} {f g : a ⟶ b} (η : Hom₂ f g) : liftHom F f ⟶ liftHom F g :=
  η.rec (motive := fun {_ _ f g} _ => liftHom F f ⟶ liftHom F g)
-- Authors: Yuma Mizuno
-- Copyright (c) 2022 Yuma Mizuno. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Mathlib's `liftHom₂`, changed: by the recursor. -/
import Mathlib.CategoryTheory.Bicategory.Free
noncomputable def TrOv.CategoryTheory.FreeBicategory.liftHom₂ {B : Type u₁} [Quiver.{v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : Prefunctor B C)
open CategoryTheory Bicategory FreeBicategory
universe w₂ v₁ v₂ u₁ u₂
