













    fst : A
    snd : B fst
  []  : List A
  _∷_ : A → List A → List A
  constructor _,_
  field
  go (c , d) = plus a (plus c d) ∷ cape (a , b) xs
  go (c , d) e = plus a (plus c d) ∷ caps (a , b) xs
  go : (r : ℕ ×′ ℕ) → (plus a (fst r) ≡ plus a (fst r)) → List ℕ
  go : ℕ ×′ ℕ → List ℕ
  go : ℕ ×′ ℕ → List ℕ
  go r = plus a (fst r) ∷ capv (a , b) xs
  where
  where
  where
-- (with the binder captured, 'a' would read the helper's own first component: zero, not one)
-- a binder named r in the helper's signature, whose type also mentions the parent's 'a'
-- A clause that matches a declared record's pattern binds one name, 'r', and reads the pattern's
-- a with-function
-- an ordinary variable that the source calls r
-- Copyright 2026 Anthropic PBC
-- put back under that clause: no binder of the helper (its own record pattern, a variable the
-- source calls r, a binder of its signature) may be called 'r' again, or it captures the parent's.
-- SPDX-License-Identifier: Apache-2.0
-- variables '(r .fst)', '(r .snd)'. A where-helper or with-function that calls the parent back is
... | (c , d) = plus a (plus c d) ∷ capw (a , b) xs
_×′_ : Set → Set → Set
A ×′ B = Σ′ A (λ _ → B)
cape (a , b) (x ∷ xs) = go x
cape (a , b) [] = []
cape : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
cape-it : cape (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
cape-it = refl
caps (a , b) (x ∷ xs) = go x refl
caps (a , b) [] = []
caps : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
caps-it : caps (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
caps-it = refl
capv (a , b) (x ∷ xs) = go x
capv (a , b) [] = []
capv : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
capv-it : capv (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
capv-it = refl
capw (a , b) (x ∷ xs) with dup x
capw (a , b) [] = []
capw : ℕ ×′ ℕ → List ℕ → List ℕ
capw-it : capw (suc zero , zero) (zero ∷ []) ≡ (suc zero ∷ [])
capw-it = refl
data List (A : Set) : Set where
dup : ℕ → ℕ ×′ ℕ
dup n = n , n
infixr 4 _,_
infixr 5 _∷_
module Capture where
open import Base
open Σ′
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record Σ′ (A : Set) (B : A → Set) : Set where
