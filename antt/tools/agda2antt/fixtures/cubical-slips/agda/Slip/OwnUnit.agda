







  tt : Unit
  tt2 : Unit
-- Agda's unit type has η, and the own type has not.
-- Copyright 2026 Anthropic PBC
-- its 'tt', beside Agda's unit type, for which the converter writes antt's 'Unit' and 'tt'.
-- SPDX-License-Identifier: Apache-2.0
-- This module's own Unit, with a level as antt's built-in one has and with two elements, and
c : U.Unit
c = U.tt
conv : U.Unit → Unit {ℓ-zero}
conv u = tt2
data Unit {ℓ : Level} : Type ℓ where
g : Unit {ℓ-zero} → ℕ
g tt = zero
g tt2 = suc zero
import Cubical.Data.Unit.Base as U
module Slip.OwnUnit where
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Cubical.Foundations.Prelude
test-g : g (conv c) ≡ suc zero
test-g = refl
test-η : (x : U.Unit) → x ≡ U.tt
test-η x = refl
{-# OPTIONS --cubical --guardedness #-}
