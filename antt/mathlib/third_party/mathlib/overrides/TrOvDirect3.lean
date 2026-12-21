-- Copyright (c) 2024 Jack McKoen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jack McKoen
-- Copyright (c) 2020 Bhavik Mehta. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Bhavik Mehta
-- Copyright (c) 2019 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison, Markus Himmel
-- Copyright (c) 2020 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison, Bhavik Mehta
-- Copyright (c) 2026 Jonas van der Schaaf. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jonas van der Schaaf, Dagur Asgeirsson
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Comonadicity
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.Condensed.Light.Sequence
import Batteries.Tactic.OpenPrivate
/-! What repeats the old bodies of `Fork.ofι` and `Cofork.ofπ`, by cases. -/
open CategoryTheory Limits
set_option linter.auxLemma false
universe a b c

theorem TrOv.CategoryTheory.Comonad.ComonadicityInternal.unitFork_π_app : type_of% @_root_.CategoryTheory.Comonad.ComonadicityInternal.unitFork_π_app.{a, b, c} := by
  intro C D _ _ F G adj B j
  cases j
  · rfl
  · exact (Comonad.ComonadicityInternal.unitFork adj B).condition

theorem TrOv.CategoryTheory.Monad.MonadicityInternal.counitCofork_ι_app : type_of% @_root_.CategoryTheory.Monad.MonadicityInternal.counitCofork_ι_app.{a, b, c} := by
  intro C D _ _ G F adj B j
