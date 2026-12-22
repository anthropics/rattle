























    fst : A
    snd : B fst
  []  : List A
  _∷_ : A → List A → List A
  constructor _,_
  field
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  inl : A → A ⊎ B
  inr : B → A ⊎ B
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)
  tt : ⊤
-- (a) 'here' and 'there' at 'y ∷ ys', inside a pair that is the function's own argument
-- (a′) the same with the component's type behind a one-clause name
-- (b) the same under 'inl', with a plain clause for 'inr'
-- (c) an absurd pattern where every constructor clashes with the index
-- (d) an absurd pattern at a type that a function computes from another argument of the clause
-- (e) the same under 'inl', beside an equation matched by 'refl'
-- 1 + 3 = 4
-- 2 + (1 + 1) = 4
-- constructor, and '()' where every constructor clashes or the type computes to an empty one
-- Copyright 2026 Anthropic PBC
-- Matches inside a declared pair that the converter must see that antt will take (src/uncurry.rs,
-- matches_solvable and indices_solvable): a family with SEVERAL constructors at an index written as a
-- SPDX-License-Identifier: Apache-2.0
absBP : (b : Bool) → Σ′ (T b) (λ _ → ℕ) → ℕ
absBP false (() , n)
absBP true  (t , n)  = suc n
absBP-it : absBP true (tt , two) ≡ three
absBP-it = refl
data _∈_ {A : Set} (x : A) : List A → Set where
data _⊎_ (A B : Set) : Set where
data List (A : Set) : Set where
data ⊤ : Set where
data ⊥ : Set where
five  = suc four
four  = suc three
infixr 4 _,_
infixr 5 _∷_
Mem : ℕ → ℕ → List ℕ → Set
Mem y′ y ys = y′ ∈ (y ∷ ys)
mib : (b : Bool) (z x : ℕ) → Σ′ (T b) (λ _ → x ≡ z) ⊎ ℕ → ℕ
mib b     z x (inr k)          = plus k x
mib false z x (inl (() , e))
mib true  z x (inl (t , refl)) = plus z z
mib-it : mib true two two (inl (tt , refl)) ≡ four
mib-it = refl
mib-it′ : mib false two three (inr two) ≡ five
mib-it′ = refl
module PairGuard where
noneP : (y : ℕ) → Σ′ ℕ (λ _ → y ∈ []) → ℕ
noneP y (n , ())
one   = suc zero
one two three four five : ℕ
open import Base
open Σ′
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
posN : (y : ℕ) (ys : List ℕ) → Σ′ ℕ (λ y′ → Mem y′ y ys) → ℕ
posN y ys (y′ , here)    = y
posN y ys (y′ , there m) = suc (suc y′)
posN-it : posN one (two ∷ []) (two , there here) ≡ four
posN-it = refl
posP : (y : ℕ) (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ (y ∷ ys)) → ℕ → ℕ
posP y ys (y′ , here)    k = plus y k
posP y ys (y′ , there m) k = plus y′ (plus k k)
posP-it : posP one (two ∷ []) (one , here) three ≡ four
posP-it = refl
posP-it′ : posP one (two ∷ []) (two , there here) one ≡ four
posP-it′ = refl
record Σ′ (A : Set) (B : A → Set) : Set where
step : (y : ℕ) (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ (y ∷ ys)) ⊎ ℕ → ℕ
step y ys (inl (y′ , here))    = y
step y ys (inl (y′ , there m)) = suc (suc y′)
step y ys (inr k)              = plus k k
step-it : step one (two ∷ []) (inl (two , there here)) ≡ four
step-it = refl
step-it′ : step three [] (inl (three , here)) ≡ three
step-it′ = refl
T : Bool → Set
T false = ⊥
T true  = ⊤
three = suc two
two   = suc one
