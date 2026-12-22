













    fst : A
    snd : B fst
  []  : List A
  _∷_ : A → List A → List A
  constructor _,_
  field
  go : ℕ ×′ ℕ → List ℕ
  go y = map (λ { (c , d) → plus a (plus c d) }) (y ∷ []) ++ capl (a , b) xs
  where
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)
-- a nested pattern, in a λ whose body also uses a variable of the enclosing clause
-- an inline pattern-matching λ over a declared record's constructor
-- Copyright 2026 Anthropic PBC
-- does for a clause's record pattern (RecordPat).
-- Inline pattern-matching λs over a declared record's constructor, 'λ { (a , b) → … }': antt's
-- itself: the λ's binder must keep off the clause's (Capture)
-- records have η, so the converter binds one name and reads the fields by projections, as it
-- SPDX-License-Identifier: Apache-2.0
-- such a λ inside a where-helper that is put back under a clause which binds a record pattern
[]       ++ ys = ys
_++_ : {A : Set} → List A → List A → List A
_×′_ : Set → Set → Set
A ×′ B = Σ′ A (λ _ → B)
capl (a , b) (x ∷ xs) = go x
capl (a , b) [] = []
capl : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
capl-it : capl (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
capl-it = refl
data List (A : Set) : Set where
infixr 4 _,_
infixr 5 _∷_
map : {A B : Set} → (A → B) → List A → List B
map f (x ∷ xs) = f x ∷ map f xs
map f []       = []
module RecordLam where
open import Base
open Σ′
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record Σ′ (A : Set) (B : A → Set) : Set where
sums : List (ℕ ×′ ℕ) → List ℕ
sums = map (λ { (a , b) → plus a b })
sums-it : sums ((suc zero , suc zero) ∷ (zero , suc zero) ∷ []) ≡ (suc (suc zero) ∷ suc zero ∷ [])
sums-it = refl
sums3 : ℕ → List (ℕ ×′ (ℕ ×′ ℕ)) → List ℕ
sums3 k = map (λ { (a , b , c) → plus k (plus a (plus b c)) })
sums3-it : sums3 (suc zero) ((suc zero , zero , suc zero) ∷ []) ≡ (suc (suc (suc zero)) ∷ [])
sums3-it = refl
swap : {A B : Set} → A ×′ B → B ×′ A
swap = λ { (a , b) → b , a }
