-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- eqList's declared result type, Cmp (List A), is a name for a function type, so its clauses match
-- two arguments past the signature's binders; its recursive call stands under a 'with'. The
-- converter finds the matched argument's position in the signature with that type unfolded.
module AliasResult where
open import Base

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

-- a name for a function type
Cmp : Set → Set
Cmp A = A → A → Bool

eqℕ : Cmp ℕ
eqℕ zero    zero    = true
eqℕ zero    (suc _) = false
eqℕ (suc _) zero    = false
eqℕ (suc m) (suc n) = eqℕ m n

eqList : {A : Set} → Cmp A → Cmp (List A)
eqList c []       []       = true
eqList c []       (y ∷ ys) = false
eqList c (x ∷ xs) []       = false
eqList c (x ∷ xs) (y ∷ ys) with c x y
... | false = false
... | true  = eqList c xs ys

eqList-it : eqList eqℕ (zero ∷ suc zero ∷ []) (zero ∷ suc zero ∷ []) ≡ true
eqList-it = refl

-- the same where antt makes the match by index equations: the third argument, which the clauses
-- bind past the declared binders, comes before the equalities in the call of the hypothesis
double : ℕ → ℕ
double zero    = zero
double (suc n) = suc (suc (double n))

isZero : ℕ → Bool
isZero zero    = true
isZero (suc _) = false

data U : ℕ → Set where
  leaf : (m : ℕ) → U (double m)
  node : {n : ℕ} → U n → U n
