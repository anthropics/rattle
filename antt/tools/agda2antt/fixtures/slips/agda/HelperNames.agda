-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HelperNames where
open import Base
open import HelperNamesDep

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = plus (f n) (g n)

-- The converter folds h's twice-used λ into a private definition, for which 'h-λ₀' is the
-- first name it would take; the imported 'h.λ₀' is spelled so.
h : ℕ → ℕ
h n = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) (h.λ₀ n)

-- h.λ₀ zero is 3, the λ at 3 is 2, and 2 + 2 is 4.
h-it : h zero ≡ suc (suc (suc (suc zero)))
h-it = refl

-- A clause variable spelled like the name of f's folded λ.
f : (ℕ → ℕ) → ℕ → ℕ
f f-λ₀ n = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) (f-λ₀ n)

-- The variable is the constant 0, the λ at 0 is 1, and 1 + 1 is 2.
f-it : f (λ _ → zero) zero ≡ suc (suc zero)
