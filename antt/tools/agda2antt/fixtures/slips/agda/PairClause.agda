-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Matches inside a declared pair that the converter judges CASE BY CASE (src/uncurry.rs,
-- matches_solvable): where a clause has constructors at earlier arguments, antt meets the
-- component at the type with those constructors in it
module PairClause where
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

data Fin : ℕ → Set where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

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

-- (a) a CONSTRUCTOR's pattern at a type that is a data type only at each clause's own patterns:
-- 'T b' is ⊤ where the clause has 'true' at b, and empty where it has 'false'
tf : (b : Bool) → Σ′ ℕ (λ _ → T b) → ℕ → ℕ
tf true  (n , tt) k = plus n k
tf false (n , ()) k

tf-it : tf true (two , tt) three ≡ five
tf-it = refl

-- (b) membership in a list that an EARLIER argument's match makes empty or a cons: the index is a
-- plain variable in the type, and '[]' or 'y ∷ ys' where antt meets the component
mem : (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ ys) → ℕ
mem []       (y′ , ())
mem (y ∷ ys) (y′ , here)    = y
mem (y ∷ ys) (y′ , there m) = suc y′

mem-it : mem (one ∷ two ∷ []) (two , there here) ≡ three
mem-it = refl

-- (c) 'Fin n' where the clause has 'zero' at n: every constructor clashes there
fin : (n : ℕ) → Σ′ (Fin n) (λ _ → ℕ) → ℕ
fin zero    (() , k)
fin (suc n) (i , k) = plus n k

fin-it : fin three (fz , two) ≡ four
fin-it = refl

-- (d) every clause has a constructor at b and a VARIABLE at a: antt splits b and then solves
-- a ≔ dbl n, a variable that occurs nowhere else in the indices; in the 'false' clause that lets
-- antt come to the clash of 'true' with 'false'
dbl : ℕ → ℕ
dbl n = plus n n

data R : ℕ → Bool → Set where
  r1 : (n : ℕ) → R (dbl n) true
  r2 : (n : ℕ) → R n false

lone : (a : ℕ) (b : Bool) → Σ′ ℕ (λ _ → R a b) → ℕ
lone a true  (k , r1 n) = plus k n
lone a false (k , r2 _) = plus k a

-- 1 + 2 = 3
lone-it : lone four true (one , r1 two) ≡ three
lone-it = refl

-- 1 + 4 = 5
lone-it′ : lone four false (one , r2 four) ≡ five
lone-it′ = refl

data P′ : ℕ → Set where
  p0 : P′ zero
  ps : (n : ℕ) → P′ (suc n)

