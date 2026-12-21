-- Copyright (c) 2022 Yuma Mizuno. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yuma Mizuno
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Bicategory.Free
/-! Mathlib's `liftHom₂`, changed: by the recursor. -/
open CategoryTheory Bicategory FreeBicategory
universe w₂ v₁ v₂ u₁ u₂

noncomputable def TrOv.CategoryTheory.FreeBicategory.liftHom₂ {B : Type u₁} [Quiver.{v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : Prefunctor B C)
    {a b : FreeBicategory B} {f g : a ⟶ b} (η : Hom₂ f g) : liftHom F f ⟶ liftHom F g :=
