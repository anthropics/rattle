-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Applied once, opened: constructor terms and patterns, a record literal, projections as
-- functions and as copatterns, an indexed copy, a constructor passed unapplied.
module Once where

open import Base
open import Param ℕ

two : List
two = zero ∷ (suc zero ∷ [])

length-two : length two ≡ suc (suc zero)
length-two = refl

p : Pair
p = mkPair zero (suc zero)

fst-swap : Pair.fst (swap p) ≡ suc zero
fst-swap = refl
