





    other : ℕ
    λ₀ : ℕ → ℕ
  field
-- As 'self' of HelperNames, with a prefix operator whose name parts join to 'self': the
-- converter names an operator's folded λs by its name parts, 'self-λ₀', while the operator's
-- Copyright 2026 Anthropic PBC
-- own name is 'self_'; so the block's word is primed here too: 'self′-λ₀'.
-- SPDX-License-Identifier: Apache-2.0
both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = plus (f n) (g n)
module HelperNamesOp where
open import Base
open Rec
other (self n) = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) n
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero n = n
record Rec (f : ℕ → ℕ) : Set where
self-it : other (self zero) ≡ suc (suc zero)
self-it = refl
self_ : ℕ → Rec (λ { zero → suc zero ; (suc m) → m })
λ₀ (self n) = λ _ → zero
