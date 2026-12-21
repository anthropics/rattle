-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A 'with' whose branch matches 'refl' and so DETERMINES a variable of the parent's clause, or
-- matches a constructor on one. The with-function has that variable, and every variable whose
-- type mentions it, as arguments OF ITS OWN (src/withs.rs stays_own; fixtures/slips/README.md)
module WithDetermines where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

even? : ℕ → Bool
even? zero          = true
even? (suc zero)    = false
even? (suc (suc n)) = even? n

data T : Set where
  lf   : ℕ → T
  node : T → T → T

data Cmp (i n : ℕ) : Set where
  differ : Cmp i n
  same   : i ≡ n → Cmp i n

-- a comparison that computes. (Its own 'with' makes no cycle: the recursive call is the
-- matched value, and the function Agda makes for the 'with' does not call 'cmp'.)
cmp : (i n : ℕ) → Cmp i n
cmp zero    zero    = same refl
cmp zero    (suc n) = differ
cmp (suc i) zero    = differ
cmp (suc i) (suc n) with cmp i n
... | differ    = differ
... | same refl = same refl

-- (a) 'same refl' determines the clause's LAST variable, n (n ≔ i, on the equality's index
-- side): the with-function keeps n as an argument of its own and takes l, r and i from the
-- clause
reach : T → ℕ → ℕ → ℕ
reach (lf v)     i n = plus v (plus (dbl i) n)
reach (node l r) i n with cmp i n
... | differ    = reach l i (suc n)
... | same refl = suc (reach r i i)

data Tag (i : ℕ) : Set where
  tag : ℕ → Tag i

untag : {i : ℕ} → Tag i → ℕ
untag (tag m) = m

retag : {i j : ℕ} → Tag i → Tag j
retag (tag m) = tag m

-- (b) n stands BEFORE i, so 'same refl' determines i (i ≔ n, on the equality's parameter side),
-- in the MIDDLE of the clause's variables; h's type mentions i, d's does not: the with-function
-- keeps i and h and takes l, r, n and d. The weights (v + 2n + 4i + 8d + 16h) tell exchanges apart
span : T → (n i d : ℕ) → Tag i → ℕ
span (lf v)     n i d h =
  plus v (plus (dbl n) (plus (dbl (dbl i)) (plus (dbl (dbl (dbl d))) (dbl (dbl (dbl (dbl (untag h))))))))
span (node l r) n i d h with cmp i n
... | differ    = span l n (suc i) d (retag h)
... | same refl = suc (span r n n d h)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

