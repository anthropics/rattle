-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A clause that matches a declared record's pattern binds one name, 'r', and reads the pattern's
-- variables '(r .fst)', '(r .snd)'. A where-helper or with-function that calls the parent back is
-- put back under that clause: no binder of the helper (its own record pattern, a variable the
-- source calls r, a binder of its signature) may be called 'r' again, or it captures the parent's.
module Capture where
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

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

cape : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
cape (a , b) [] = []
cape (a , b) (x ∷ xs) = go x
  where
  go : ℕ ×′ ℕ → List ℕ
  go (c , d) = plus a (plus c d) ∷ cape (a , b) xs

