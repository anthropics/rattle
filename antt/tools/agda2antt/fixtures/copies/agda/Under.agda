-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Copies under a module's own parameters and under binders: the original's parameter is given
-- by terms over what is bound there.
module Under where

open import Base
import Param

module In (X : Set) (f : X → X) where
  open Param (X → X) public

  ys : List
  ys = f ∷ []

  r : Pair
  r = mkPair f f

  firstOf : Pair → X → X
  firstOf q = Pair.fst q
