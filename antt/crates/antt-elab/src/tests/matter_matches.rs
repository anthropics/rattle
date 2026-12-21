// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The findings of the compiler of matches, each on a real text: its kind, its place, and its data as the report's `matter` has them, pinned in the golden text beside this file
//! (`matter_matches.golden.txt`). Nothing else reads the fields that no word prints. WHAT IT DOES NOT PIN: a term that no word of the message prints, which the report writes as `{"term": null}`
//! whatever the term is; the fields of the codes in [`NOT_DRAWN`]; what a field holds elsewhere, where it is absent in its row; and a form of a small enum that no row reaches. To make it anew: `ANTT_BLESS_MATTER_MATCHES=1 cargo test -p antt-elab --lib tests::matter_matches::`; then READ its
//! difference: each datum is to be true of its text. (The words of these findings are pinned on samples built by hand, in `matches_words`, and on texts in `matches_words_of_texts`.)

use super::matter_decl::{first_error, in_the_report};
use crate::matter::matches::CODES;
use std::collections::BTreeSet;

/// A code, and a text whose last refused declaration is first refused under it.
const ROWS: &[(&str, &str)] = &[
    // (fixtures/matches/R.18.3-Arity-two-numbers-of-patterns)
    (
        "match-clauses-differ-in-their-number-of-patterns",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ → ℕ
f zero = λ m. m
f (suc n) m = m
"#,
    ),
    // (written for this test)
    (
        "pattern-at-no-function-type",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

more : ℕ → ℕ
more zero b = b
more (suc a) b = a
"#,
    ),
    // (written for this test)
    (
        "clause-binds-too-few-dimensions",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

sq : ℕ → (i j : 𝕀) → ℕ [ ]
sq zero i = λ j. zero
sq (suc n) i = λ j. n
"#,
    ),
    // (fixtures/matches/R.18.3-NotExactSplit-no-column-qualifies)
    (
        "match-not-exact-split",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ → ℕ
f zero m = zero
f (n , k) zero = n
f n (suc m) = m
"#,
    ),
    // (fixtures/matches/R.18.3-Scope-a-clause-names-a-hypothesis)
    (
        "match-hypothesis-named-in-a-clause",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ
f zero = zero
f (suc (n → h)) = h
"#,
    ),
    // (fixtures/matches/R.18.3-HypothesisOnANestedPattern-on-a-nested-pattern)
    (
        "match-hypothesis-on-a-nested-pattern",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ
f = elim [ zero ↦ zero | suc zero ↦ zero | suc (suc (m → h)) ↦ h ]
"#,
    ),
    // (fixtures/matches/R.18.3-HypothesisBlank-a-blank-that-the-field-does-not-decide)
    (
        "match-blank-of-a-hypothesis-undecided",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data W : ℕ → Type 0 where
  w0 : W zero
  ws : (m k : ℕ) → W k → W (suc m)

abbrev pub f : {n : ℕ} → W (suc n) → ℕ
f = elim [ ws m k (r → h) ↦ h ]
"#,
    ),
    // (fixtures/matches/R.18.3-Overlap-two-clauses-at-a-leaf)
    (
        "match-overlap",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ → ℕ
f zero m = zero
f (suc n) m = m
f (suc k) j = k
"#,
    ),
    // (fixtures/matches/R.18.3-WrongConstructor-a-constructor-of-another-type)
    (
        "match-wrong-constructor",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev pub f : ℕ → ℕ
f true = zero
f (suc n) = n
"#,
    ),
    // (written for this test)
    (
        "match-constructor-arity",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

f : ℕ → ℕ
f zero = zero
f (suc n m) = n
"#,
    ),
    // (written for this test)
    (
        "match-no-such-implicit-field",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec : ℕ → Type 0 where
  nil : Vec zero
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)

h : {k : ℕ} → Vec k → ℕ
h nil = zero
h (cons {z = m} x xs) = m
"#,
    ),
    // (written for this test)
    (
        "implicit-named-again",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec : ℕ → Type 0 where
  nil : Vec zero
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)

h : {k : ℕ} → Vec k → ℕ
h nil = zero
h (cons {n} {n = m} x xs) = m
"#,
    ),
    // (written for this test)
    (
        "match-implicit-field-named-out-of-order",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec : ℕ → Type 0 where
  nil : Vec zero
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)

h : {k : ℕ} → Vec k → ℕ
h nil = zero
h (cons x {n = m} xs) = m
"#,
    ),
    // (fixtures/matches/R.18.3-HypothesisOfNoRecursiveField-on-a-field-that-is-not-recursive)
    (
        "match-hypothesis-of-no-recursive-field",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev pub f : L → ℕ
f = elim [ nil ↦ zero | cons (a → h) t ↦ h ]
"#,
    ),
    // (fixtures/surface/reject/clauses/ElimWithOneMotiveStillCannotNameAHypothesisOfAnotherSort.antt)
    (
        "match-hypothesis-where-no-motive-is-written",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infixl 7 ◌*◌
abbrev ◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + m * n

abbrev n1 : ℕ
n1 = suc zero

abbrev n2 : ℕ
n2 = suc n1

abbrev n3 : ℕ
n3 = suc n2

abbrev n10 : ℕ
n10 = (n2 + n3) + (n2 + n3)

mutual
  data Tree : Type 0 where
    leaf : ℕ → Tree
    node : Forest → Tree

  data Forest : Type 0 where
    nil : Forest
    cons : Tree → Forest → Forest

a : Tree → ℕ
a t = elim t as (λ _. ℕ) [ leaf n ↦ n | node (f → h) ↦ zero ]
"#,
    ),
    // (fixtures/matches/R.18.3-MissingCase-local-elim-leaves-a-case-out)
    (
        "match-missing-case",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ
f n = suc (elim n [ zero ↦ zero ])
"#,
    ),
    // (fixtures/matches/R.18.3-MissingCase-absurd-clause-at-a-case-that-stands)
    (
        "match-elim-with-no-cases-is-missing-a-case",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ
f x = elim x [ ]
"#,
    ),
    // (fixtures/matches/R.18.3-CaseLeftOut-written-motive-leaves-a-case-out)
    (
        "match-no-case-for-a-constructor-under-a-written-motive",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ
f n = elim n as (λ _. ℕ) [ zero ↦ zero ]
"#,
    ),
    // (fixtures/matches/R.18.3-Unreachable-clause-for-a-refuted-case)
    (
        "match-unreachable-clause",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)

abbrev pub g : Fin zero → ℕ
g (fz k) = zero
g (fs k i) = zero
"#,
    ),
    (
        "match-clause-covers-nothing",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub g : ℕ → ℕ
g zero = zero
g (suc n) = n
g n = n
"#,
    ),
    // (fixtures/matches/R.18.3-NotData-head-a-record)
    (
        "match-on-no-data-type",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ × ℕ → ℕ
f zero = zero
"#,
    ),
    (
        "match-argument-of-a-call-is-at-no-record-type",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

abbrev U : Bool → Type 0
U true = ℕ × ℕ × ℕ
U false = ℕ × ℕ

f : (c : Bool) → U c → ℕ
f true (k, zero, m) = zero
f true (k, suc n, m) = f false (k, n)
f false r = zero
"#,
    ),
    // (fixtures/matches/R.18.3-ExpectedRecord-tuple-at-a-data-type)
    (
        "match-tuple-pattern-at-no-record",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ → ℕ
f (a , b) = a
"#,
    ),
    // (written for this test)
    (
        "match-records-pattern-at-no-record",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

f : ℕ → ℕ → ℕ
f zero record { x = a } = a
f (suc n) m = m
"#,
    ),
    // (fixtures/matches/R.18.3-TupleArity-three-parts-at-a-pair)
    (
        "tuple-pattern-of-another-length",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ × ℕ → ℕ
f (a , b , c) = a
"#,
    ),
    // (fixtures/matches/R.18.3-Inaccessible-at-a-neutral)
    (
        "match-constructor-pattern-at-a-decided-value",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Holds : ℕ → Type 0 where
  holds : (n : ℕ) → Holds n

abbrev pub f : (g : ℕ → ℕ) (a : ℕ) → Holds (g a) → ℕ
f g a (holds zero) = zero
f g a (holds (suc m)) = m
"#,
    ),
    // (fixtures/matches/R.18.3-GoalIsAPretype-a-subtype-goal)
    (
        "match-goal-is-a-pretype",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev pub f : (i : 𝕀) → Bool → (ℕ [ i = 0 ↦ zero ])
f i true = zero
f i false = zero
"#,
    ),
    // (fixtures/matches/R.18.3-GoalIsNoFunction-goal-is-a-number)
    (
        "match-goal-is-no-function",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : ℕ
f = elim [ zero ↦ zero | suc n ↦ n ]
"#,
    ),
    // (fixtures/matches/R.18.3-GoalIsNoFunction-goal-over-a-function-domain)
    (
        "match-goal-has-no-argument-to-match-on",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : (ℕ → ℕ) → ℕ
f = elim [ zero ↦ zero | suc n ↦ n ]
"#,
    ),
    // (fixtures/matches/R.18.3-StaysOver-at-an-opening)
    (
        "match-argument-at-a-pretype-depends-on-what-is-matched-on",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : (i : 𝕀) (p : ℕ × ℕ) (y : ℕ [ i = 0 ↦ p.0 ]) → ℕ
f i (a , b) y = a
"#,
    ),
    // (fixtures/matches/R.21.2.18-direction-fixed-by-a-pretype)
    (
        "match-equation-changes-the-type-of-an-argument-at-a-pretype",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : (i : 𝕀) (c n : ℕ) (e : Id ℕ c n) (y : ℕ [ i = 0 ↦ n ]) → ℕ
f i c n refl y = zero
"#,
    ),
    // (fixtures/matches/R.21.2.3-sides-convert-refl)
    (
        "match-equation-sides-are-the-same",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub g : (A : Type 0) (a : A) → Id A a a → ℕ
g A a refl = zero
"#,
    ),
    // (fixtures/matches/R.18.3-Stuck-LeftOut-block-typed-over-a-later-argument)
    (
        "match-solving-an-equation-leaves-behind-what-depends-on-it",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data G (B : ℕ → Type 0) (k : (p : ℕ) → B p → ℕ) (p : ℕ) : ℕ → Type 0 where
  c : (f : B p) → G B k p (k p f)

mod _ (B : ℕ → Type 0) (k : (p : ℕ) → B p → ℕ) where
  abbrev pub t : (n p : ℕ) → G B k p n → ℕ
  t n p (c f) = zero
"#,
    ),
    // (fixtures/matches/R.21.2.23-solved-from-inside-a-cube)
    (
        "match-equation-solves-across-a-dimension-with-faces",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data S¹ : Type 0 where
  pt : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ pt | i = 1 ↦ pt ]
pub data Z0 : ℕ → Type 0 where
  z0 : Z0 zero

abbrev pub fz0 : (n : ℕ) → S¹ → Z0 n → ℕ
fz0 n pt z0 = zero
fz0 n (loop i) z0 = zero
"#,
    ),
    // (fixtures/matches/R.21.2.1-crossing-at-a-function-type)
    (
        "match-equation-solves-a-variable-by-what-stands-after-it",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Eq (x : ℕ → ℕ) : (ℕ → ℕ) → Type 0 where
  rf : Eq x x

abbrev pub f3 : (w : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (y : ℕ) → Eq w (k y) → ℕ
f3 _ k y rf = y
"#,
    ),
    // (fixtures/matches/R.21.2.72-a-side-may-become-a-variable)
    (
        "match-side-of-an-equation-at-a-record-type-may-become-a-variable",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data E2 : ℕ × ℕ → Type 0 where
  c2 : (c d : ℕ) → E2 (c , d)

mod _ (h : ℕ → ℕ) where
  abbrev pub f : (p : ℕ × ℕ) → E2 (h p.0 , p.1) → ℕ
  f p (c2 c d) = c
"#,
    ),
    // (fixtures/matches/R.21.2.15-index-a-variable-in-scope)
    (
        "match-no-step-solves-the-equation",
        r#"abbrev pub sym : (A : Type 0) (a b : A) → Id A a b → Id A b a
sym A a b p = elim p [ refl ↦ refl ]
"#,
    ),
    // (written for this test)
    (
        "match-split-inside-a-cube",
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  pt : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ pt | i = 1 ↦ pt ]
data D (s : S¹) : Type 0 where
  d : D s

f : (i : 𝕀) → (D (loop i) → ℕ) [ i = 0 ↦ λ _. zero ]
f i d = zero
"#,
    ),
    // (fixtures/matches/R.18.3-PatternAtAPretype-constructor-at-a-subtype)
    (
        "match-pattern-at-a-pretype",
        r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub f : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) → ℕ
