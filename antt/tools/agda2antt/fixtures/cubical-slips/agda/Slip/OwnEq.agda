






  refl : x ≡ x
-- 'to-own' takes a path: a constant one is a λ over the interval.
-- A path assumed: under either reading of its type this is admitted.
-- A path proved.
-- converter writes the support module's '_≡_' by name.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- This module's own inductive equality, beside the built-in path type, for which the
data _≡_ {ℓ} {A : Type ℓ} (x : A) : A → Type ℓ where
import Cubical.Foundations.Prelude as P
infix 4 _≡_
module Slip.OwnEq where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude hiding (_≡_ ; refl)
own : suc zero + suc zero ≡ suc (suc zero)
own = refl
path : Path ℕ (suc zero + suc zero) (suc (suc zero))
path = P.refl
to-own : (x y : ℕ) → Path ℕ x y → x ≡ x
to-own x y p = refl
use : suc zero ≡ suc zero
use = to-own (suc zero) (suc zero) (λ _ → suc zero)
{-# OPTIONS --cubical --guardedness #-}
