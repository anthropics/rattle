-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.OwnEq where

open import Cubical.Foundations.Prelude hiding (_≡_ ; refl)
import Cubical.Foundations.Prelude as P
open import Cubical.Data.Nat.Base

-- This module's own inductive equality, beside the built-in path type, for which the
-- converter writes the support module's '_≡_' by name.
infix 4 _≡_
data _≡_ {ℓ} {A : Type ℓ} (x : A) : A → Type ℓ where
  refl : x ≡ x
