








    fst : A
    snd : B
  constructor _,_
  field
-- Constructor patterns of a declared record (not the built-in Σ) with record patterns nested
-- Copyright 2026 Anthropic PBC
-- inside them: antt's records have eta, so the whole pattern is one variable there and its
-- SPDX-License-Identifier: Apache-2.0
-- two such arguments, one with a record pattern in its first field
-- variables are read through projections.
both (a , _) ((_ , d) , _) = third (a , (true , d))
both : Pair ℕ ℕ → Pair (Pair ℕ ℕ) Bool → ℕ
both-it : both (zero , zero) ((zero , suc zero) , false) ≡ suc zero
both-it = refl
infixr 4 _,_
module RecordPat where
open import Base
record Pair (A B : Set) : Set where
rotate (a , (b , c)) = c , (b , a)
rotate : Pair ℕ (Pair Bool ℕ) → Pair ℕ (Pair Bool ℕ)
rotate-it : third (rotate (zero , (true , suc zero))) ≡ zero
rotate-it = refl
third (_ , (_ , c)) = c
third : Pair ℕ (Pair Bool ℕ) → ℕ
