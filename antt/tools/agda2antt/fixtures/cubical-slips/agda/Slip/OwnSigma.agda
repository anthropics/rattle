-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.OwnSigma where

open import Cubical.Foundations.Prelude hiding (Σ)
open import Cubical.Data.Nat.Base

-- This module's own Σ, of the built-in one's type, which means Π.
Σ : ∀ {ℓ ℓ'} (A : Type ℓ) (B : A → Type ℓ') → Type (ℓ-max ℓ ℓ')
Σ A B = (x : A) → B x

own : Type
own = Σ ℕ (λ _ → ℕ)

-- The built-in Σ short of its second argument, for which the converter writes the support
