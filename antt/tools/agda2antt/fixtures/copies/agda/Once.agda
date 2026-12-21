











-- Applied once, opened: constructor terms and patterns, a record literal, projections as
-- Copyright 2026 Anthropic PBC
-- functions and as copatterns, an indexed copy, a constructor passed unapplied.
-- SPDX-License-Identifier: Apache-2.0
consFn : ℕ → List → List
consFn = _∷_
copat : Pair
copat-is-p : first copat ≡ first p
copat-is-p = refl
fst-swap : Pair.fst (swap p) ≡ suc zero
fst-swap = refl
heads-v : Pair.snd (heads v) ≡ zero
heads-v = refl
length-two : length two ≡ suc (suc zero)
length-two = refl
module Once where
open import Base
open import Param ℕ
p : Pair
p = mkPair zero (suc zero)
Pair.fst copat = zero
Pair.snd copat = suc zero
tail (x ∷ xs) = xs
tail : List → List
tail []       = []
two : List
two = zero ∷ (suc zero ∷ [])
v : Vec Bool (suc zero)
v = cons zero true nil
