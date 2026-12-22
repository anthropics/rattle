





    other : ℕ
    λ₀ : ℕ → ℕ
  field
-- are rendered, takes the next number, 'self-λ₁'.
-- As 'self' of HelperNames, with the twice-used λ in a field's body only: the where block is
-- Copyright 2026 Anthropic PBC
-- made first and names the field's value 'self-λ₀', and the folded λ, named while the fields
-- SPDX-License-Identifier: Apache-2.0
both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = plus (f n) (g n)
module HelperNamesBody where
open import Base
open Rec
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero n = n
record Rec : Set where
self : ℕ → Rec
self n .other = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) n
self n .λ₀ = λ _ → zero
self-it : other (self zero) ≡ suc (suc zero)
self-it = refl
