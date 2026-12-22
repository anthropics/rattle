




























    fst : A
    snd : B fst
  constructor _,_
  differ : Cmp i n
  field
  lf   : ℕ → T
  link : {m m′ : ℕ} (c : Chain m) (e : suc m ≡ m′) → Chain m′
  node : T → T → T
  plus v (plus (dbl n) (plus (dbl (dbl i)) (plus (dbl (dbl (dbl d))) (dbl (dbl (dbl (dbl (untag h))))))))
  same   : i ≡ n → Cmp i n
  stop : Chain zero
  tag : ℕ → Tag i
-- (a) 'same refl' determines the clause's LAST variable, n (n ≔ i, on the equality's index
-- (b) n stands BEFORE i, so 'same refl' determines i (i ≔ n, on the equality's parameter side),
-- (c) two matched values; 'refl' inside a declared pair's pattern determines the HIDDEN m′
-- (d) a with-clause MATCHES on a variable of the parent's clause, b, by its constructors: the
-- (m′ ≔ suc k), which stands BEFORE the recursive field c; e's type mentions m′: the
-- 0 ≠ 1: span (lf 1) 1 1 1 (tag 1) = 1 + 2 + 4 + 8 + 16 = 31
-- 1 = 1: 1 + span (lf 2) 1 1 0 (tag 1) = 1 + (2 + 2 + 4 + 0 + 16) = 25
-- 1 ≠ 2: reach (lf 1) 1 3 = 1 + (2 + 3) = 6
-- 2 = 2 twice: 2 + reach (lf 3) 2 2 = 2 + (3 + (4 + 2)) = 11
-- A 'with' whose branch matches 'refl' and so DETERMINES a variable of the parent's clause, or
-- a = 0 is even, b = false: dbl (tilt (lf 2) true 1) = 6
-- a = 0 is even, b = true: tilt (lf 1) false 1 = 2
-- a = 0 is even, k = 1: 2 + weigh c1 1; 1 is odd: 1 + weigh stop 1 = 2; together 4
-- a = 1 is odd: 1 + tilt (lf 2) true 2 = 5
-- a = 1 is odd: 1 + weigh c1 1 = 3
-- a comparison that computes. (Its own 'with' makes no cycle: the recursive call is the
-- clause
-- Copyright 2026 Anthropic PBC
-- in the MIDDLE of the clause's variables; h's type mentions i, d's does not: the with-function
-- keeps i and h and takes l, r, n and d. The weights (v + 2n + 4i + 8d + 16h) tell exchanges apart
-- matched value, and the function Agda makes for the 'with' does not call 'cmp'.)
-- matches a constructor on one. The with-function has that variable, and every variable whose
-- side): the with-function keeps n as an argument of its own and takes l, r and i from the
-- SPDX-License-Identifier: Apache-2.0
-- type mentions it, as arguments OF ITS OWN (src/withs.rs stays_own; fixtures/slips/README.md)
-- what 'e' says, as a pair of a number and an equation about m′
-- with-function keeps b as an argument of its own and takes l, r and a from the clause
-- with-function keeps m′ and e and takes m, c and a
... | differ    = differ
... | differ    = reach l i (suc n)
... | differ    = span l n (suc i) d (retag h)
... | k , refl | false = suc (weigh c a)
... | k , refl | true  = plus (dbl k) (weigh c (suc a))
... | same refl = same refl
... | same refl = suc (reach r i i)
... | same refl = suc (span r n n d h)
c1 : Chain one
c1 = link stop refl
c2 : Chain two
c2 = link c1 refl
cmp (suc i) (suc n) with cmp i n
cmp (suc i) zero    = differ
cmp : (i n : ℕ) → Cmp i n
cmp zero    (suc n) = differ
cmp zero    zero    = same refl
data Chain : ℕ → Set where
data Cmp (i n : ℕ) : Set where
data T : Set where
data Tag (i : ℕ) : Set where
dbl : ℕ → ℕ
dbl n = plus n n
even? (suc (suc n)) = even? n
even? (suc zero)    = false
even? : ℕ → Bool
even? zero          = true
five  = suc four
four  = suc three
infixr 4 _,_
inv : {m m′ : ℕ} → suc m ≡ m′ → Σ′ ℕ (λ k → suc k ≡ m′)
inv {m} e = m , e
module WithDetermines where
one   = suc zero
one two three four five six : ℕ
open import Base
open Σ′
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
reach (lf v)     i n = plus v (plus (dbl i) n)
reach (node l r) i n with cmp i n
reach : T → ℕ → ℕ → ℕ
reach-it : reach (node (lf one) (lf five)) one two ≡ six
reach-it = refl
reach-it′ : reach (node (lf one) (node (lf two) (lf three))) two two ≡ suc (dbl five)
reach-it′ = refl
record Σ′ (A : Set) (B : A → Set) : Set where
retag (tag m) = tag m
retag : {i j : ℕ} → Tag i → Tag j
six   = suc five
span (lf v)     n i d h =
span (node l r) n i d h with cmp i n
span : T → (n i d : ℕ) → Tag i → ℕ
span-it : span (node (lf one) (lf zero)) one zero one (tag one) ≡ suc (dbl (plus (dbl five) five))
span-it = refl
span-it′ : span (node (lf one) (lf two)) one one zero (tag one) ≡ suc (dbl (dbl six))
span-it′ = refl
three = suc two
tilt (lf v)     b     a = plus v a
tilt (node l r) b     a with even? a
tilt (node l r) b     a | false = suc (tilt r b (suc a))
tilt (node l r) false a | true  = dbl (tilt r true (suc a))
tilt (node l r) true  a | true  = tilt l false (suc a)
tilt : T → Bool → ℕ → ℕ
tilt-it : tilt (node (lf one) (lf two)) true zero ≡ two
tilt-it = refl
tilt-it′ : tilt (node (lf one) (lf two)) false zero ≡ six
tilt-it′ = refl
tilt-odd : tilt (node (lf one) (lf two)) true one ≡ five
tilt-odd = refl
two   = suc one
untag (tag m) = m
untag : {i : ℕ} → Tag i → ℕ
weigh (link c e) a with inv e | even? a
weigh : {m′ : ℕ} → Chain m′ → ℕ → ℕ
weigh stop       a = a
weigh-it : weigh c2 zero ≡ four
weigh-it = refl
weigh-it′ : weigh c2 one ≡ three
weigh-it′ = refl
