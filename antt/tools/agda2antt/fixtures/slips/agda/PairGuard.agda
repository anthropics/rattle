-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Matches inside a declared pair that the converter must see that antt will take (src/uncurry.rs,
-- matches_solvable and indices_solvable): a family with SEVERAL constructors at an index written as a
-- constructor, and '()' where every constructor clashes or the type computes to an empty one
module PairGuard where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data ⊥ : Set where
data ⊤ : Set where
  tt : ⊤

T : Bool → Set
T true  = ⊤
T false = ⊥

one two three four five : ℕ
one   = suc zero
two   = suc one
three = suc two
four  = suc three
five  = suc four

-- (a) 'here' and 'there' at 'y ∷ ys', inside a pair that is the function's own argument
posP : (y : ℕ) (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ (y ∷ ys)) → ℕ → ℕ
posP y ys (y′ , here)    k = plus y k
posP y ys (y′ , there m) k = plus y′ (plus k k)

