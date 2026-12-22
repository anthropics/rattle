




-- A function split over a pair whose clauses also hold a twice-used pattern-matching λ. The
-- converter renders such a declaration more than once, to decide which λs to fold, and the
-- Copyright 2026 Anthropic PBC
-- is taken.
-- SPDX-License-Identifier: Apache-2.0
-- split's helper must be 's-split' each time: an earlier rendering's helper is not a name that
-- The λ at 2 is 1, and 1 + 1 is 2.
both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = f n + g n
module Slip.FoldSplit where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude
s (suc a , b) n = both (λ { zero → n ; (suc m) → m }) (λ { zero → n ; (suc m) → m }) n
s (zero , b) n = zero
s : (x : Σ ℕ (λ _ → ℕ)) → ℕ → ℕ
test-s : s (suc zero , zero) (suc (suc zero)) ≡ suc (suc zero)
test-s = refl
{-# OPTIONS --cubical --guardedness #-}
