-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Inline pattern-matching λs over a declared record's constructor, 'λ { (a , b) → … }': antt's
-- records have η, so the converter binds one name and reads the fields by projections, as it
-- does for a clause's record pattern (RecordPat).
module RecordLam where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

_×′_ : Set → Set → Set
A ×′ B = Σ′ A (λ _ → B)

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

