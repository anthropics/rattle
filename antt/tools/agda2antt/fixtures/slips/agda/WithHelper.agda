













  []  : List A
  _∷_ : A → List A → List A
  just    : A → Maybe A
  nothing : Maybe A
-- a with-function that is in the clause's own order already (the matched value needs every
-- an accumulator before the matched argument: the scrutinee does not need it, so Agda puts it
-- behind the scrutinee, and the with-function's binders are the clause's in another order
-- Copyright 2026 Anthropic PBC
-- Recursive functions that match on a computed value by 'with': Agda lifts the with-function to
-- scrutinee, then the rest), and the two call each other.
-- SPDX-License-Identifier: Apache-2.0
-- the top level over the clause's variables (those the scrutinee needs first, then the
-- variable of the clause, so nothing is re-ordered), with-clauses naming the variable afresh
-- with-clauses written out, naming the clause's variables afresh
... | false = countZ acc xs
... | just b  = b ∷ filterMap f as
... | nothing = filterMap f as
... | true  = countZ (suc acc) xs
countZ : ℕ → List ℕ → ℕ
countZ acc (x ∷ xs) with isZero x
countZ acc []       = acc
countZ-it : countZ zero (zero ∷ (suc zero ∷ (zero ∷ []))) ≡ suc (suc zero)
countZ-it = refl
countZ′ : ℕ → List ℕ → ℕ
countZ′ acc (x ∷ xs) with isZero x
countZ′ acc []       = acc
countZ′ n (y ∷ ys) | false = countZ′ n ys
countZ′ n (y ∷ ys) | true  = countZ′ (suc n) ys
countZ′-it : countZ′ zero (zero ∷ (suc zero ∷ (zero ∷ []))) ≡ suc (suc zero)
countZ′-it = refl
data List (A : Set) : Set where
data Maybe (A : Set) : Set where
downZ (suc m) | false = suc (downZ m)
downZ (suc m) | true  = zero
downZ (suc n) with isZero n
downZ : ℕ → ℕ
downZ zero    = zero
downZ-it : downZ (suc (suc (suc zero))) ≡ suc (suc zero)
downZ-it = refl
filterMap : {A B : Set} → (A → Maybe B) → List A → List B
filterMap f (a ∷ as) with f a
filterMap f [] = []
filterMap-it : filterMap keepZero (zero ∷ (suc zero ∷ (zero ∷ []))) ≡ (zero ∷ (zero ∷ []))
filterMap-it = refl
isZero (suc n) = false
isZero : ℕ → Bool
isZero zero    = true
keepZero (suc n) = nothing
keepZero : ℕ → Maybe ℕ
keepZero zero    = just zero
module WithHelper where
open import Base
