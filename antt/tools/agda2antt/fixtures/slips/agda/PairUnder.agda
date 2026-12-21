



















    fst : A
    snd : B fst
  constructor _,_
  field
  inl : A → A ⊎ B
  inr : B → A ⊎ B
-- (a) a pair under 'inl' only; the 'refl' equates two of the function's own arguments
-- (b) a pair under both constructors
-- (c) another argument is matched too, in the clauses of one constructor only
-- (d) a sum in a sum: the new function for 'inl' is itself of the shape and is taken in its turn
-- (e) a caller in the same file, on a sum that is a variable: it goes on calling 'both'
-- 1 + (2 + 2) = 5
-- 5 + 5 = 10
-- A function that other files may call and that matches a constructor ('refl') inside a declared
-- and is left one clause for each of them, which calls a new function (src/uncurry.rs)
-- Copyright 2026 Anthropic PBC
-- n is 2: 3 + 2 = 5
-- pair that stands directly UNDER another constructor ('inl', 'inr'): it keeps its argument list
-- SPDX-License-Identifier: Apache-2.0
both : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) ⊎ Σ′ ℕ (λ n → suc n ≡ m) → ℕ
both m (inl (n , refl)) = n
both m (inr (n , refl)) = suc (suc (suc n))
both-it : both three (inl (three , refl)) ≡ three
both-it = refl
both-it′ : both three (inr (two , refl)) ≡ five
both-it′ = refl
data _⊎_ (A B : Set) : Set where
deep : (m : ℕ) → (Σ′ ℕ (λ n → n ≡ m) ⊎ ℕ) ⊎ Σ′ ℕ (λ n → suc n ≡ m) → ℕ
deep m (inl (inl (n , refl))) = n
deep m (inl (inr k))          = plus k m
deep m (inr (n , refl))       = suc (suc n)
deep-it : deep three (inl (inl (three , refl))) ≡ three
deep-it = refl
deep-it′ : deep three (inl (inr two)) ≡ five
deep-it′ = refl
deep-it″ : deep three (inr (two , refl)) ≡ four
deep-it″ = refl
five  = suc four
four  = suc three
infixr 4 _,_
memb : (z x : ℕ) → Σ′ ℕ (λ n → x ≡ z) ⊎ ℕ → ℕ
memb z x (inl (n , refl)) = plus n (plus z z)
memb z x (inr m)          = plus m x
memb-it : memb two two (inl (one , refl)) ≡ five
memb-it = refl
memb-it′ : memb two three (inr one) ≡ four
memb-it′ = refl
module PairUnder where
one   = suc zero
one two three four five : ℕ
open import Base
open Σ′
pick2 : Bool → (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) ⊎ ℕ → ℕ
pick2 b     m (inr k)          = plus k k
pick2 false m (inl (n , refl)) = suc n
pick2 true  m (inl (n , refl)) = n
pick2-it : pick2 false three (inl (three , refl)) ≡ four
pick2-it = refl
pick2-it′ : pick2 true three (inr two) ≡ four
pick2-it′ = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record Σ′ (A : Set) (B : A → Set) : Set where
three = suc two
twice : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) ⊎ Σ′ ℕ (λ n → suc n ≡ m) → ℕ
twice m s = plus (both m s) (both m s)
twice-it : twice three (inr (two , refl)) ≡ plus five five
twice-it = refl
two   = suc one
