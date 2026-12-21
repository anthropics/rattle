










































    fst : A
    snd : B fst
    ta tb tc : ℕ
    we : X ≡ suc (Tri.tb wt)
    wt : Tri
  []  : List A
  _∷_ : A → List A → List A
  constructor _,_
  constructor tri
  constructor wit
  field
  field
  field
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  go ._ (wit (tri p q r) refl) = plus p (plus q r)
  go : (X : ℕ) → Wit X → ℕ
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  k1 : K1 (suc zero)
  k2 : (n : ℕ) → K1 (suc (suc n))
  p0 : P′ zero
  pf : PR a false
  ps : (n : ℕ) → P′ (suc n)
  pt : PR a true
  q1 : (n : ℕ) → R1 (dbl n) true
  r1 : (n : ℕ) → R (dbl n) true
  r2 : (n : ℕ) → R n false
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)
  tt : ⊤
  where
-- 'T b' is ⊤ where the clause has 'true' at b, and empty where it has 'false'
-- ('.zero') once 'p0' forces it: no catch-all, so that clause is not read in the 'suc' branch
-- (a) a CONSTRUCTOR's pattern at a type that is a data type only at each clause's own patterns:
-- (b) membership in a list that an EARLIER argument's match makes empty or a cons: the index is a
-- (c) 'Fin n' where the clause has 'zero' at n: every constructor clashes there
-- (d) every clause has a constructor at b and a VARIABLE at a: antt splits b and then solves
-- (e) one clause has a constructor at a; in the other Agda records the variable a as a DOT
-- (f) Agda records m as a dot INSIDE the earlier argument's pattern ('suc .zero', 'suc .(suc n)')
-- (g) a variable and constructors at the component in clauses that a LATER argument tells apart:
-- (h) a RECORD's own pattern at an earlier field of the pair, and 'refl' at a type that holds a
-- (i) the absurd clause comes first and has a variable at a: Agda's case tree splits the Bool first,
-- (j) no clause has a constructor at a, so a is still a variable where the absurd pattern is met
-- (k) an earlier matched argument has a among its type's PARAMETERS, not its indices: that match
-- (l) a variable beside a constructor at an argument of a plain data type: the emitter writes the
-- 1 + 2 = 3
-- 1 + 4 = 5
-- 2 + (3 + 3) = 8
-- a ≔ dbl n, a variable that occurs nowhere else in the indices; in the 'false' clause that lets
-- antt come to the clash of 'true' with 'false'
-- component at the type with those constructors in it
-- Copyright 2026 Anthropic PBC
-- Matches inside a declared pair that the converter judges CASE BY CASE (src/uncurry.rs,
-- matches_solvable): where a clause has constructors at earlier arguments, antt meets the
-- once 'k1' or 'k2 n' forces it: antt sees a blank there, which this very match solves
-- plain variable in the type, and '[]' or 'y ∷ ys' where antt meets the component
-- projection of that field: the record's pattern refines nothing that antt sees
-- second clause out for 'false' (for 'true' the first clause takes it), and antt gets an exact tree
-- so where the absurd pattern is met a is still a variable and takes 'dbl n'
-- solves nothing of a
-- SPDX-License-Identifier: Apache-2.0
-- they never stand in one branch
apart : (a : ℕ) → Σ′ ℕ (λ _ → P′ a) → Bool → ℕ
apart a (k , p0)   false = suc k
apart a (k , ps n) false = n
apart a (k , x)    true  = k
apart-it : apart three (one , ps two) false ≡ two
apart-it = refl
apart-it′ : apart three (one , ps two) true ≡ one
apart-it′ = refl
blank (suc m) (k , k1)   = plus k m
blank (suc m) (k , k2 n) = plus n m
blank : (a : ℕ) → Σ′ ℕ (λ _ → K1 a) → ℕ
blank zero    (k , ())
blank-it : blank one (four , k1) ≡ four
blank-it = refl
blank-it′ : blank three (four , k2 one) ≡ three
blank-it′ = refl
data _∈_ {A : Set} (x : A) : List A → Set where
data Fin : ℕ → Set where
data K1 : ℕ → Set where
data List (A : Set) : Set where
data PR (a : ℕ) : Bool → Set where
data P′ : ℕ → Set where
data R : ℕ → Bool → Set where
data R1 : ℕ → Bool → Set where
data ⊤ : Set where
data ⊥ : Set where
dbl : ℕ → ℕ
dbl n = plus n n
dot (suc m) (k , ps n) = plus k m
dot : (a : ℕ) → Σ′ ℕ (λ _ → P′ a) → ℕ
dot a       (k , p0)   = k
dot-it : dot three (one , ps two) ≡ three
dot-it = refl
dot-it′ : dot zero (five , p0) ≡ five
dot-it′ = refl
fin (suc n) (i , k) = plus n k
fin : (n : ℕ) → Σ′ (Fin n) (λ _ → ℕ) → ℕ
fin zero    (() , k)
fin-it : fin three (fz , two) ≡ four
fin-it = refl
first (suc m) true  (k , x)  = m
first : (a : ℕ) → Bool → Σ′ ℕ (λ _ → R1 a false) → ℕ
first a       false (k , ())
first zero    true  (k , x)  = k
five  = suc four
four  = suc three
infixr 4 _,_
infixr 5 _∷_
lone : (a : ℕ) (b : Bool) → Σ′ ℕ (λ _ → R a b) → ℕ
lone a false (k , r2 _) = plus k a
lone a true  (k , r1 n) = plus k n
lone-it : lone four true (one , r1 two) ≡ three
lone-it = refl
lone-it′ : lone four false (one , r2 four) ≡ five
lone-it′ = refl
mem (y ∷ ys) (y′ , here)    = y
mem (y ∷ ys) (y′ , there m) = suc y′
mem : (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ ys) → ℕ
mem []       (y′ , ())
mem-it : mem (one ∷ two ∷ []) (two , there here) ≡ three
mem-it = refl
module PairClause where
one   = suc zero
one two three four five : ℕ
open import Base
open Σ′
param : (a : ℕ) → PR a true → Σ′ ℕ (λ _ → P′ a) → ℕ
param a pt (k , p0)   = k
param a pt (k , ps n) = n
param-it : param three pt (one , ps two) ≡ two
param-it = refl
plain : (a : ℕ) → Bool → Σ′ ℕ (λ _ → R1 a false) → ℕ
plain a false (k , ())
plain a true  (k , x)  = k
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record Tri : Set where
record Wit (X : ℕ) : Set where
record Σ′ (A : Set) (B : A → Set) : Set where
rp : ℕ → ℕ → ℕ
rp x a = go (suc a) (wit (tri x a (suc x)) refl)
rp-it : rp two three ≡ plus five three
rp-it = refl
T : Bool → Set
T false = ⊥
T true  = ⊤
tf : (b : Bool) → Σ′ ℕ (λ _ → T b) → ℕ → ℕ
tf false (n , ()) k
tf true  (n , tt) k = plus n k
tf-it : tf true (two , tt) three ≡ five
tf-it = refl
three = suc two
two   = suc one
wide : Bool → Σ′ ℕ (λ _ → P′ zero) → ℕ
wide b    (k , p0) = suc k
wide true (k , p0) = k
wide-it : wide false (three , p0) ≡ plus three one
wide-it = refl
