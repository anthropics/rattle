-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.SharedPat where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base

-- The sharing pass (src/emit/share.rs) beside a pattern-matching λ over Agda's built-in Σ. The
-- converter writes such a λ with its pattern's text as the binder, 'λ (a , b). …': one string
-- that binds two names, and the pass must take it for both (the README's entry SharedPat)
spread : ℕ → ℕ → ℕ → ℕ → Σ ℕ (λ _ → ℕ)
spread a b c d = (a + (b + c)) , (d + (c + b))

ap : (Σ ℕ (λ _ → ℕ) → ℕ) → Σ ℕ (λ _ → ℕ) → ℕ
ap f t = f t

ap₂ : (Σ (Σ ℕ (λ _ → ℕ)) (λ _ → ℕ) → ℕ) → Σ (Σ ℕ (λ _ → ℕ)) (λ _ → ℕ) → ℕ
