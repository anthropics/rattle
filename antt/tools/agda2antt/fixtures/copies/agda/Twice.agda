




-- and at Bool.
-- Applied twice at different arguments in one module: both copies are the one original, at ℕ
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Param
isZero (suc n) = false
isZero : ℕ → Bool
isZero zero    = true
module Twice where
open import Base
private module B = Param Bool
private module N = Param ℕ
zeros (x N.∷ xs) = isZero x B.∷ zeros xs
zeros : N.List → B.List
zeros N.[]       = B.[]
zeros-length : B.length (zeros (zero N.∷ (suc zero N.∷ N.[]))) ≡ N.length (zero N.∷ (zero N.∷ N.[]))
zeros-length = refl
