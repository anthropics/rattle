











  count (g ∷ gs) = suc (count gs)
  count : List → ℕ
  count []       = zero
  firstOf : Pair → X → X
  firstOf q = Pair.fst q
  open Param (X → X) public
  r : Pair
  r = mkPair f f
  vv : Vec ℕ (suc zero)
  vv = cons f zero nil
  ys : List
  ys = f ∷ []
-- by terms over what is bound there.
-- Copies under a module's own parameters and under binders: the original's parameter is given
-- Copyright 2026 Anthropic PBC
-- from outside, at bound variables
-- SPDX-License-Identifier: Apache-2.0
g : (n : ℕ) → let open Param (n ≡ n) in List
g n = let open Param (n ≡ n) in refl ∷ []
h : (B : Set) (b : B) → let open Param B in Pair
h B b = let open Param B in mkPair b b
h-fst : Param.Pair.fst (h Bool true) ≡ true
h-fst = refl
import Param
k : (Y : Set) (y : Y → Y) → In.List Y y
k Y y = In._∷_ {Y} {y} y (In.[] {Y} {y})
module In (X : Set) (f : X → X) where
module Under where
open import Base
