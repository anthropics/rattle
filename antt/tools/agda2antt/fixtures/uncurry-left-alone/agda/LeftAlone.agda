-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- functions that match inside a declared record's pair pattern ('refl', mostly): the uncurrying
-- pass (src/uncurry.rs) must leave them, or their ARGUMENT LISTS, alone; the README says which
module LeftAlone where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

one : ℕ
one = suc zero

-- a helper handed over as a function value: a call of it leaves the pair out
app : (Σ′ ℕ (λ x → dbl one ≡ dbl x) → ℕ) → ℕ
app f = f (one , refl)

handed : ℕ → ℕ
handed k = app (go (dbl one))
  where
  go : (K : ℕ) → Σ′ ℕ (λ x → K ≡ dbl x) → ℕ
  go ._ (x , refl) = plus k x

-- a helper whose 'refl' determines a COMPONENT of the pair: Agda shows a dot pattern INSIDE the
-- pair pattern
inside : ℕ → ℕ
inside k = go (one , refl)
  where
  go : Σ′ ℕ (λ x → x ≡ one) → ℕ
  go (x , refl) = plus k x

-- a helper in a NAMED where module, which another function (and another file) can call as
-- 'Out.go': the pass does not look at it at all
outside : ℕ → ℕ
outside k = go (dbl one) (one , refl)
  module Out where
  go : (K : ℕ) → Σ′ ℕ (λ x → K ≡ dbl x) → ℕ
  go ._ (x , refl) = plus k x

other : ℕ
other = Out.go zero (dbl one) (one , refl)

-- a definition of an anonymous section, named and lifted like a where-helper, that TWO functions
-- use, each on its own variable: whichever is taken for its parent, the other's use comes from
-- outside that clause's where block, so it is not private, and the report says who uses it
module _ (k : ℕ) where
  shared : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  shared ._ (x , refl) = plus k (dbl x)

uses-own : ℕ → ℕ
uses-own k = shared k (plus k one) (one , refl)

uses-other : ℕ → ℕ
uses-other k = shared k (plus k zero) (zero , refl)

-- three more sections' definitions of that shape, each with another of the uses that show it is
-- not private: a TYPE that mentions it …
module _ (k : ℕ) where
  in-type : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  in-type ._ (x , refl) = plus k (dbl x)

in-type-lemma : (k : ℕ) → in-type k (plus k one) (one , refl) ≡ plus k (dbl one)
in-type-lemma k = refl

-- … TWO clauses of one function …
module _ (k : ℕ) where
  two-clauses : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  two-clauses ._ (x , refl) = plus k (dbl x)

both-clauses : ℕ → Bool → ℕ
both-clauses k true  = two-clauses k (plus k one) (one , refl)
both-clauses k false = two-clauses k (plus k zero) (zero , refl)

-- … and a call that does not pass the caller's own variable first
module _ (k : ℕ) where
  at-another : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  at-another ._ (x , refl) = plus k (dbl x)

calls-at-another : ℕ → ℕ
calls-at-another k = at-another (suc k) (plus (suc k) one) (one , refl)

-- an ordinary function that calls itself through its where-helper: a copy of it and it would
-- call each other, so it is left as Agda has it and the report says so
cyc : ℕ → Σ′ ℕ (λ x → x ≡ one) → ℕ
cyc zero    (x , refl) = x
cyc (suc k) (x , refl) = again k
  where
  again : ℕ → ℕ
  again j = cyc j (one , refl)

-- a definition of an anonymous section that two functions use (so it is not private) AND that
-- calls itself (so no copy is made either): the report gives both reasons
module _ (k : ℕ) where
  both-ways : ℕ → (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  both-ways zero    ._ (x , refl) = x
  both-ways (suc j) ._ (x , refl) = both-ways j _ (x , refl)

bw-a : ℕ → ℕ
bw-a k = both-ways k zero (plus k one) (one , refl)

bw-b : ℕ → ℕ
bw-b k = both-ways k one (plus k one) (one , refl)

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

-- the pair stands under 'inl', and another clause has a variable there: not every clause names a
-- constructor at that argument, so the function is left as Agda has it and the report says so
half : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) ⊎ ℕ → ℕ
half m (inl (n , refl)) = n
half m s                = zero

-- a sum in a sum, with a pair directly under the outer 'inr' too: new functions are made for the
-- outer 'inl' and 'inr'; the one for 'inl' has a variable at the inner sum in one clause, so it
-- cannot be taken in its turn, and everything is undone: 'nest' is left as Agda has it
nest : (m : ℕ) → (Σ′ ℕ (λ n → n ≡ m) ⊎ ℕ) ⊎ Σ′ ℕ (λ n → n ≡ m) → ℕ
nest m (inl (inl (n , refl))) = n
nest m (inl s)                = zero
nest m (inr (k , refl))       = k

-- A constructor that no clause matches must be impossible FOR ANTT, which takes the index
-- equations in order and stops at the first it cannot solve. 'r1' clashes at 'true' against 'false'
-- only AFTER 'dbl n' against 'suc m', which antt cannot solve: it wants a clause for 'r1'
data R : ℕ → Bool → Set where
  r1 : (n : ℕ) → R (dbl n) true
  r2 : (n : ℕ) → R n false

late : (m : ℕ) → Σ′ ℕ (λ _ → R (suc m) false) → ℕ
late m (k , r2 n) = plus k m

-- the same for an absurd pattern: every constructor must be so refuted, and 'q1' is not
data R1 : ℕ → Bool → Set where
  q1 : (n : ℕ) → R1 (dbl n) true

