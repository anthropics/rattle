
























































    fst : A
    snd : B fst
    t1 : R1 a false
    t2 : P′ a
  again : ℕ → ℕ
  again j = cyc j (one , refl)
  at-another ._ (x , refl) = plus k (dbl x)
  at-another : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  both-ways (suc j) ._ (x , refl) = both-ways j _ (x , refl)
  both-ways : ℕ → (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  both-ways zero    ._ (x , refl) = x
  constructor _,_
  constructor mk3
  field
  field
  go (x , refl) = plus k x
  go ._ (x , refl) = plus k x
  go ._ (x , refl) = plus k x
  go : (K : ℕ) → Σ′ ℕ (λ x → K ≡ dbl x) → ℕ
  go : (K : ℕ) → Σ′ ℕ (λ x → K ≡ dbl x) → ℕ
  go : Σ′ ℕ (λ x → x ≡ one) → ℕ
  in-type ._ (x , refl) = plus k (dbl x)
  in-type : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  inl : A → A ⊎ B
  inr : B → A ⊎ B
  mk2 : ℕ → ℕ → V2
  module Out where
  p0 : P′ zero
  ps : (n : ℕ) → P′ (suc n)
  q1 : (n : ℕ) → R1 (dbl n) true
  q30 : Q3 zero
  q31 : Q3 (suc zero)
  q3s : (n : ℕ) → Q3 (suc (suc n))
  q40 : Q4 zero
  q41 : Q4 (suc zero)
  q4s : (n : ℕ) → Q4 (suc (suc n))
  q4w : (n : ℕ) → Q4 n
  qa : (n : ℕ) → Q n zero true
  qb : (n : ℕ) → Q n n false
  r1 : (n : ℕ) → R (dbl n) true
  r2 : (n : ℕ) → R n false
  s2a : (n : ℕ) → S2 (suc (dbl n)) true
  s2b : (n : ℕ) → S2 n false
  shared ._ (x , refl) = plus k (dbl x)
  shared : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  tt : ⊤
  two-clauses ._ (x , refl) = plus k (dbl x)
  two-clauses : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  wa1 : (n : ℕ) → RV3 (mk2 n (dbl n)) true
  wa2 : (v : V2) → RV3 v false
  where
  where
  where
-- 'false' only the second clause applies, and there 'q1' ('r1') is not refuted (as in 'lateA' and
-- 'late'); the first clause's variable at the component takes nothing of that branch
-- 'Out.go': the pass does not look at it at all
-- ('q31' makes m zero, 'q3s n' makes it 'suc n') is no variable any more where the component is met
-- (an exact case split); 'r2' forces b, a dot in Agda's record, where the converter writes none out
-- a and b are plain variables in the TYPE, but these clauses have constructors at a's and b's own
-- a can be solved once: refuting q1 at the first component takes a ≔ dbl n, and the match at the
-- a clause with a variable at the component and 'true' after it covers only where the Bool is true:
-- A constructor that no clause matches must be impossible FOR ANTT, which takes the index
-- a constructor's pattern beside a variable at a type that is computed: antt wants an exact case
-- a definition of an anonymous section that two functions use (so it is not private) AND that
-- a definition of an anonymous section, named and lifted like a where-helper, that TWO functions
-- a field at two indices: 'n' takes 'a' from the first, the second is then 'a' against 'a', which
-- a helper handed over as a function value: a call of it leaves the pair out
-- a helper in a NAMED where module, which another function (and another file) can call as
-- a helper whose 'refl' determines a COMPONENT of the pair: Agda shows a dot pattern INSIDE the
-- a sum in a sum, with a pair directly under the outer 'inr' too: new functions are made for the
-- a variable of an earlier argument's pattern that ANOTHER indexed match of the clause solves
-- against 'suc m' is stuck before the clash. The pass reads the indices there: both are left alone.
-- against x, which antt cannot solve
-- an ordinary function that calls itself through its where-helper: a copy of it and it would
-- antt never deletes, so the clash at the third index is never reached
-- arguments: antt meets the component at 'R1 (suc m) false' (or 'R (suc m) false'), where 'dbl n'
-- call each other, so it is left as Agda has it and the report says so
-- calls itself (so no copy is made either): the report gives both reasons
-- cannot be taken in its turn, and everything is undone: 'nest' is left as Agda has it
-- component at 'R1 (suc m) false', stuck before the clash: the pass reads the type there too
-- constructor at that argument, so the function is left as Agda has it and the report says so
-- constructors at a's and b's own arguments, so antt distinguishes those first and meets the
-- Copyright 2026 Anthropic PBC
-- equations in order and stops at the first it cannot solve. 'r1' clashes at 'true' against 'false'
-- every clause all the same, so antt meets 'R1 zero false' and 'R1 (suc m) false', not 'R1 a false'
-- functions that match inside a declared record's pair pattern ('refl', mostly): the uncurrying
-- is an elim expression, and in that the function's own variable a cannot take 'dbl n'
-- not private: a TYPE that mentions it …
-- one clause of variables and an absurd pattern: antt compiles no clauses for it, its 'elim x [ ]'
-- only AFTER 'dbl n' against 'suc m', which antt cannot solve: it wants a clause for 'r1'
-- outer 'inl' and 'inr'; the one for 'inl' has a variable at the inner sum in one clause, so it
-- outside that clause's where block, so it is not private, and the report says who uses it
-- pair pattern
-- pass (src/uncurry.rs) must leave them, or their ARGUMENT LISTS, alone; the README says which
-- second component, 'P′ a', needs a as a variable too (antt in fact splits that one first)
-- seven more that antt refuses once taken apart (MissingCases), each for a reason of its own
-- SPDX-License-Identifier: Apache-2.0
-- split, and the converter can write first-match clauses out only at a plain data type
-- takes 'suc m' as a field's value) and the match that solves m is made in a later case
-- the absurd clause has a VARIABLE at a and is told apart from the clauses that have constructors
-- the clause that matches 'r2' has VARIABLES at a and b; the clauses around it have constructors
-- the next clause, with a VARIABLE after the component, is met where it is false too
-- the pair stands under 'inl', and another clause has a variable there: not every clause names a
-- the same for an absurd pattern: every constructor must be so refuted, and 'q1' is not
-- the same where the clause that stands first when a is split has a TRUE variable in 'suc m' (q4w
-- the type behind a one-clause name: a and b are variables in the TYPE, but the clauses have
-- the variable x occurs TWICE in the one index: 'dbl n' against x after n has taken x is 'dbl x'
-- there and a variable at the component. antt wants every clause to match at an argument or none
-- there by the Bool to the RIGHT of a: Agda's case tree, which the emitter writes out, splits a for
-- three more sections' definitions of that shape, each with another of the uses that show it is
-- two clauses that a LATER argument tells apart do not cover for each other: where the Bool is
-- use, each on its own variable: whichever is taken for its parent, the other's use comes from
-- … and a call that does not pass the caller's own variable first
-- … TWO clauses of one function …
again : (a : ℕ) → T3 a → ℕ
again a (mk3 () (ps n))
again a (mk3 () p0)
app : (Σ′ ℕ (λ x → dbl one ≡ dbl x) → ℕ) → ℕ
app f = f (one , refl)
around (suc m) true (k , x)    = suc zero
around : (a : ℕ) (b : Bool) → Σ′ ℕ (λ _ → R a b) → ℕ
around a       b    (k , r2 _) = suc (suc zero)
around zero    b    (k , x)    = zero
both-clauses : ℕ → Bool → ℕ
both-clauses k false = two-clauses k (plus k zero) (zero , refl)
both-clauses k true  = two-clauses k (plus k one) (one , refl)
bw-a : ℕ → ℕ
bw-a k = both-ways k zero (plus k one) (one , refl)
bw-b : ℕ → ℕ
bw-b k = both-ways k one (plus k one) (one , refl)
calls-at-another : ℕ → ℕ
calls-at-another k = at-another (suc k) (plus (suc k) one) (one , refl)
cyc (suc k) (x , refl) = again k
cyc : ℕ → Σ′ ℕ (λ x → x ≡ one) → ℕ
cyc zero    (x , refl) = x
data _⊎_ (A B : Set) : Set where
data P′ : ℕ → Set where
data Q : ℕ → ℕ → Bool → Set where
data Q3 : ℕ → Set where
data Q4 : ℕ → Set where
data R : ℕ → Bool → Set where
data R1 : ℕ → Bool → Set where
data RV3 : V2 → Bool → Set where
data S2 : ℕ → Bool → Set where
data V2 : Set where
data ⊤ : Set where
data ⊥ : Set where
dbl : ℕ → ℕ
dbl n = plus n n
doubled : (x : ℕ) → Σ′ ℕ (λ _ → RV3 (mk2 x x) false) → ℕ
doubled x (k , wa2 _) = k
frozen (suc m) (q4s n) (k , s2b _) = n
frozen (suc m) (q4w _) (k , s2b _) = m
frozen (suc m) q41     (k , s2b _) = k
frozen : (a : ℕ) → Q4 a → Σ′ ℕ (λ _ → S2 a false) → ℕ
frozen zero    q       (k , s2b _) = zero
gapA (suc m) false (k , ())
gapA : (a : ℕ) (b : Bool) → Σ′ ℕ (λ _ → R1 a b) → ℕ
gapA a       true  (k , r)  = k
gapA zero    false (k , r)  = suc k
gapC (suc m) false (k , r2 n) = plus k m
gapC : (a : ℕ) (b : Bool) → Σ′ ℕ (λ _ → R a b) → ℕ
gapC a       true  (k , r)    = k
gapC zero    false (k , r)    = suc k
half : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) ⊎ ℕ → ℕ
half m (inl (n , refl)) = n
half m s                = zero
handed : ℕ → ℕ
handed k = app (go (dbl one))
in-type-lemma : (k : ℕ) → in-type k (plus k one) (one , refl) ≡ plus k (dbl one)
in-type-lemma k = refl
infixr 4 _,_
inside : ℕ → ℕ
inside k = go (one , refl)
late : (m : ℕ) → Σ′ ℕ (λ _ → R (suc m) false) → ℕ
late m (k , r2 n) = plus k m
lateA : (m : ℕ) → Σ′ ℕ (λ _ → R1 (suc m) false) → ℕ
lateA m (k , ())
laterA : (a : ℕ) → Σ′ ℕ (λ _ → R1 (suc a) false) → Bool → ℕ
laterA a (k , ()) false
laterA a (k , x)  true  = k
laterC : (a : ℕ) → Σ′ ℕ (λ _ → R (suc a) false) → Bool → ℕ
laterC a (k , r2 _) false = suc k
laterC a (k , x)    true  = k
lonely : (a : ℕ) → Σ′ ℕ (λ _ → R1 a false) → ℕ
lonely a (k , ())
mixed : (b : Bool) → Σ′ ℕ (λ _ → T b) → ℕ
mixed b    (n , x)  = zero
mixed true (n , tt) = suc n
module _ (k : ℕ) where
module _ (k : ℕ) where
module _ (k : ℕ) where
module _ (k : ℕ) where
module _ (k : ℕ) where
module LeftAlone where
named (suc m) false (k , ())
named : (a : ℕ) (b : Bool) → Σ′ ℕ (λ _ → Rn a b) → ℕ
named a       true  (k , r)  = k
named zero    false (k , r)  = suc k
nest : (m : ℕ) → (Σ′ ℕ (λ n → n ≡ m) ⊎ ℕ) ⊎ Σ′ ℕ (λ n → n ≡ m) → ℕ
nest m (inl (inl (n , refl))) = n
nest m (inl s)                = zero
nest m (inr (k , refl))       = k
one : ℕ
one = suc zero
open import Base
open Σ′
other : ℕ
other = Out.go zero (dbl one) (one , refl)
outside : ℕ → ℕ
outside k = go (dbl one) (one , refl)
partly : (a : ℕ) → Σ′ ℕ (λ _ → R (suc a) false) → Bool → ℕ
partly a (k , r2 _) b    = suc k
partly a (k , x)    true = k
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record T3 (a : ℕ) : Set where
record Σ′ (A : Set) (B : A → Set) : Set where
Rn : ℕ → Bool → Set
Rn a b = R1 a b
solved (suc m) (q3s n) (k , s2b _) = plus k n
solved (suc m) q31     (k , s2b _) = suc k
solved : (a : ℕ) → Q3 a → Σ′ ℕ (λ _ → S2 a false) → ℕ
solved zero    q30     (k , s2b _) = k
spec (suc m) true  (k , x)  = m
spec : (a : ℕ) → Bool → Σ′ ℕ (λ _ → R1 a false) → ℕ
spec a       false (k , ())
spec zero    true  (k , x)  = k
T : Bool → Set
T false = ⊥
T true  = ⊤
twiceQ : (a : ℕ) → Σ′ ℕ (λ _ → Q a a true) → ℕ
twiceQ a (k , qa n) = plus k n
uses-other : ℕ → ℕ
uses-other k = shared k (plus k zero) (zero , refl)
uses-own : ℕ → ℕ
uses-own k = shared k (plus k one) (one , refl)
