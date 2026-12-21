







    (Category.assoc _ g k).trans <| (congrArg (p ≫ ·) comm.symm).trans (Category.assoc _ f h).symm
  cases j
  cases j
  cases j
  cases j <;> (simp only [InternalProjectivityProof.cocone, Cocone.ofCofork, Cofork.ofπ_ι_app]; simp)
  cases j <;> rfl
  cases j <;> rfl
  exact (Category.assoc m f h).trans <| (congrArg (m ≫ ·) comm).trans <| (Category.assoc m g k).symm.trans <| (congrArg (· ≫ k) z).trans <|
  exact (Category.id_comp _).symm
  intro C _ _ X Y f P ι ι' w h j
  intro C _ _ X Y f s j
  intro C _ P Q R S f g h k hr comm s p _ (m : s.pt ⟶ P) (z : m ≫ g = (p : s.pt ⟶ P) ≫ g)
  intro C _ T X j
  intro C _ T X j
  intro C D _ _ F G adj B j
  intro C D _ _ G F adj B j
  intros
  rename WalkingParallelPair => j
  subst h
  · exact (Category.id_comp _).symm
  · exact (Comonad.ComonadicityInternal.unitFork adj B).condition
  · exact (Monad.MonadicityInternal.counitCofork adj B).condition
  · exact s.app_one_eq_ι_comp_left.trans (Category.id_comp _).symm
  · rfl
  · rfl
-- Authors: Bhavik Mehta
-- Authors: Jack McKoen
-- Authors: Jonas van der Schaaf, Dagur Asgeirsson
-- Authors: Kim Morrison, Bhavik Mehta
-- Authors: Kim Morrison, Markus Himmel
-- Copyright (c) 2019 Kim Morrison. All rights reserved.
-- Copyright (c) 2020 Bhavik Mehta. All rights reserved.
-- Copyright (c) 2020 Kim Morrison. All rights reserved.
-- Copyright (c) 2024 Jack McKoen. All rights reserved.
-- Copyright (c) 2026 Jonas van der Schaaf. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! What repeats the old bodies of `Fork.ofι` and `Cofork.ofπ`, by cases. -/
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Monad.Comonadicity
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.Condensed.Light.Sequence
open CategoryTheory Limits
open private InternalProjectivityProof.cocone InternalProjectivityProof.cocone_ι_app from Mathlib.Condensed.Light.Sequence in
set_option linter.auxLemma false
theorem TrOv.CategoryTheory.Comonad.beckCoalgebraFork_π_app : type_of% @_root_.CategoryTheory.Comonad.beckCoalgebraFork_π_app.{a, b} := by
theorem TrOv.CategoryTheory.Comonad.ComonadicityInternal.unitFork_π_app : type_of% @_root_.CategoryTheory.Comonad.ComonadicityInternal.unitFork_π_app.{a, b, c} := by
theorem TrOv.CategoryTheory.Limits.«isoOfι._proof_2» : type_of% @isoOfι._proof_2.{a, b} := by
theorem TrOv.CategoryTheory.Limits.«ofιCongr._proof_2» : type_of% @ofιCongr._proof_2.{a, b} := by
theorem TrOv.CategoryTheory.Monad.beckAlgebraCofork_ι_app : type_of% @_root_.CategoryTheory.Monad.beckAlgebraCofork_ι_app.{a, b} := by
theorem TrOv.CategoryTheory.Monad.MonadicityInternal.counitCofork_ι_app : type_of% @_root_.CategoryTheory.Monad.MonadicityInternal.counitCofork_ι_app.{a, b, c} := by
theorem TrOv.CategoryTheory.«regularOfIsPullbackSndOfRegular._proof_8» : type_of% @regularOfIsPullbackSndOfRegular._proof_8.{a, b} := by
theorem TrOv.InternalProjectivityProof.cocone_ι_app : type_of% @InternalProjectivityProof.cocone_ι_app := by
universe a b c
