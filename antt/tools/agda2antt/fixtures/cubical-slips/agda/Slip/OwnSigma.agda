








-- 'own' is the function type and 'zt' the pair type.
-- Copyright 2026 Anthropic PBC
-- module's 'Σ' by name.
-- SPDX-License-Identifier: Apache-2.0
-- The built-in Σ short of its second argument, for which the converter writes the support
-- This module's own Σ, of the built-in one's type, which means Π.
module Slip.OwnSigma where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude hiding (Σ)
own : Type
own = Σ ℕ (λ _ → ℕ)
pair : zt
pair = suc zero , suc (suc zero)
test-own : own ≡ (ℕ → ℕ)
test-own = refl
test-zt : zt ≡ (Σ[ x ∈ ℕ ] ℕ)
test-zt = refl
zs : (ℕ → Type) → Type
zs = Σ-syntax ℕ
zt : Type
zt = zs (λ _ → ℕ)
{-# OPTIONS --cubical --guardedness #-}
Σ : ∀ {ℓ ℓ'} (A : Type ℓ) (B : A → Type ℓ') → Type (ℓ-max ℓ ℓ')
Σ A B = (x : A) → B x
