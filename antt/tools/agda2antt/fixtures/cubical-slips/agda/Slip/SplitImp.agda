



-- components, for which 'g-split' is the first name it would take; the imported 'g.split' is
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- spelled so.
-- The converter splits a function over a pair into a private definition over the pair's two
g (suc n , b) = g.split n b
g (zero , b) = zero
g : (x : Σ ℕ (λ _ → ℕ)) → ℕ
module Slip.SplitImp where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude
open import Slip.SplitDep
test-g : g (suc zero , zero) ≡ suc (suc (suc (suc (suc zero))))
test-g = refl
{-# OPTIONS --cubical --guardedness #-}
