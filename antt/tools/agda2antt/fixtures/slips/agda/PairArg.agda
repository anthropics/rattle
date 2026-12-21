-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A function that other files may call and that matches a constructor ('refl') INSIDE a declared
-- pair: antt has no pattern for a declared record, and the function's argument list must stay.
-- Its clauses go to a new function that takes the pair's fields one by one (src/uncurry.rs)
module PairArg where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

-- (a) the 'refl' equates the pair's first component with the function's own argument m
pick : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) → ℕ → ℕ
pick m (n , refl) k = plus n k

-- (b) three components: the middle one is matched, the last is a variable
mid : (m : ℕ) → Σ′ ℕ (λ n → Σ′ (n ≡ m) (λ _ → ℕ)) → ℕ
mid m (n , refl , j) = plus n (plus j j)

-- (c) the 'refl' stands last and equates the FIRST component with g under a constructor
lamf : (g : ℕ) → Σ′ ℕ (λ f → Σ′ ℕ (λ e → suc f ≡ suc g)) → ℕ
lamf g (f , e , refl) = plus (plus f f) e

data Tag : Set where
  ta tb : Tag

-- (d) two clauses, each with the pair's pattern; a constructor of a plain data type beside 'refl'
two : (m : ℕ) → Σ′ Tag (λ _ → Σ′ ℕ (λ n → n ≡ m)) → ℕ
two m (ta , n , refl) = n
two m (tb , n , refl) = suc (suc n)
