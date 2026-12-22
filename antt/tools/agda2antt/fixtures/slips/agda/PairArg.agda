

















    fst : A
    snd : B fst
  constructor _,_
  field
  ta tb : Tag
-- (a) the 'refl' equates the pair's first component with the function's own argument m
-- (b) three components: the middle one is matched, the last is a variable
-- (c) the 'refl' stands last and equates the FIRST component with g under a constructor
-- (d) two clauses, each with the pair's pattern; a constructor of a plain data type beside 'refl'
-- (e) a 'refl' at an argument AFTER the pair determines the function's own argument m, which
-- (f) a caller in the same file, on a pair that is a variable: it goes on calling 'pick'
-- 3 + (3 + 0) = 6
-- A function that other files may call and that matches a constructor ('refl') INSIDE a declared
-- Agda then shows as a dot pattern beside the pair
-- Copyright 2026 Anthropic PBC
-- f is 1: (1 + 1) + 3 = 5
-- Its clauses go to a new function that takes the pair's fields one by one (src/uncurry.rs)
-- pair: antt has no pattern for a declared record, and the function's argument list must stay.
-- SPDX-License-Identifier: Apache-2.0
after (n , ta) m refl = n
after (n , tb) m refl = suc n
after : (p : Σ′ ℕ (λ _ → Tag)) → (m : ℕ) → fst p ≡ m → ℕ
after-it : after (three , tb) three refl ≡ four
after-it = refl
data Tag : Set where
five  = suc four
four  = suc three
infixr 4 _,_
lamf : (g : ℕ) → Σ′ ℕ (λ f → Σ′ ℕ (λ e → suc f ≡ suc g)) → ℕ
lamf g (f , e , refl) = plus (plus f f) e
lamf-it : lamf one (one , three , refl) ≡ five
lamf-it = refl
mid : (m : ℕ) → Σ′ ℕ (λ n → Σ′ (n ≡ m) (λ _ → ℕ)) → ℕ
mid m (n , refl , j) = plus n (plus j j)
mid-it : mid three (three , refl , one) ≡ five
mid-it = refl
module PairArg where
one   = suc zero
one three four five : ℕ
open import Base
open Σ′
pick : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) → ℕ → ℕ
pick m (n , refl) k = plus n k
pick-it : pick three (three , refl) one ≡ four
pick-it = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record Σ′ (A : Set) (B : A → Set) : Set where
three = suc (suc one)
twice : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) → ℕ
twice m p = pick m p (pick m p zero)
twice-it : twice three (three , refl) ≡ suc five
twice-it = refl
two : (m : ℕ) → Σ′ Tag (λ _ → Σ′ ℕ (λ n → n ≡ m)) → ℕ
two m (ta , n , refl) = n
two m (tb , n , refl) = suc (suc n)
two-it : two three (ta , three , refl) ≡ three
two-it = refl
two-it′ : two three (tb , three , refl) ≡ five
two-it′ = refl
