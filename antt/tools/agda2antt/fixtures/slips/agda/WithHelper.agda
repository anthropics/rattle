-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Recursive functions that match on a computed value by 'with': Agda lifts the with-function to
-- the top level over the clause's variables (those the scrutinee needs first, then the
-- scrutinee, then the rest), and the two call each other.
module WithHelper where

open import Base

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

filterMap : {A B : Set} → (A → Maybe B) → List A → List B
filterMap f [] = []
filterMap f (a ∷ as) with f a
... | nothing = filterMap f as
... | just b  = b ∷ filterMap f as

-- an accumulator before the matched argument: the scrutinee does not need it, so Agda puts it
-- behind the scrutinee, and the with-function's binders are the clause's in another order
isZero : ℕ → Bool
isZero zero    = true
isZero (suc n) = false

countZ : ℕ → List ℕ → ℕ
countZ acc []       = acc
countZ acc (x ∷ xs) with isZero x
