// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is in no universe, written where something else is wanted: a pretype (one of each former, and a function
//! from, into and over one) and the sorts `𝕀`, `𝔽`, `[φ]`, each in every position of `POSITIONS`. None is a term, so
//! each must be refused in the user's terms (as a probe's contents: recorded as not fitting), never by an internal
//! error. The whole product is run because the road a refusal takes depends on the position and on the former.

use antt_elab::elab::error::ElabErrorKind as EK;
use antt_elab::session::{Status, check_file};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Box {ℓ} (T : Type ℓ) : Type ℓ where
  mkb : T → Box T
record Wrap {ℓ} (T : Type ℓ) : Type ℓ where
  get : T
abbrev idf {ℓ} : {X : Type ℓ} → X → X
idf x = x
abbrev tyOf {ℓ} : {X : Type ℓ} → X → Type ℓ
tyOf {X = X} x = X
abbrev fst {ℓ} : {X Y : Type ℓ} → X × Y → X
fst p = p.0
abbrev app {ℓ} : {X Y : Type ℓ} → (X → Y) → X → Y
app f x = f x
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a
abbrev pair : ℕ × ℕ
pair = (zero , zero)
abbrev wrapped : Wrap ℕ
wrapped = record { get = zero }
";

const NO_UNIVERSE: &[&str] = &[
    "(j : 𝕀) → ℕ",
    "[ 0 = 0 ] → ℕ",
    "ℕ [ 0 = 0 ↦ zero ]",
    "(φ : 𝔽) → ℕ",
    "ℕ → (j : 𝕀) → ℕ",
    "((j : 𝕀) → ℕ) → ℕ",
    "(j : 𝕀) → (ℕ [ j = 0 ↦ zero ])",
    "𝕀",
    "𝔽",
    "[ 0 = 0 ]",
];

/// A declaration of `t` with `•` for what is put in, what fits there, and `t`'s status with that.
const POSITIONS: &[(&str, &str, Status)] = &[
    // an argument whose type is an implicit argument still to be found
    (
        "abbrev t : ℕ\nt = let x = idf • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = tyOf • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = mkb • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = • ≡ • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = (• ≡◌) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = refl {a = •} in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x : Box _ = mkb • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = fst (• , •) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = app (λ y. •) ℕ in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = Wrap.get (record { get = • }) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = idf (let y = zero in •) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = idf {! • !} in zero",
        "ℕ",
        Status::HasHoles,
    ),
    // where the type wanted is known
    ("abbrev t : ℕ\nt = idf {X = •} zero", "ℕ", Status::Admitted),
    (
        "abbrev t : ℕ\nt = let x = Wrap.get {T = •} (record { get = zero }) in zero",
        "ℕ",
        Status::Admitted,
    ),
    ("abbrev t : ℕ\nt = suc •", "zero", Status::Admitted),
    ("abbrev t : Type 0\nt = •", "ℕ", Status::Admitted),
    (
        "abbrev t : ℕ\nt = zero\n  where\n  h : Type 0\n  h = •",
        "ℕ",
        Status::Admitted,
    ),
    // where nothing is expected
    ("abbrev t : ℕ\nt = let x = • in zero", "ℕ", Status::Admitted),
    (
        "abbrev t : ℕ\nt = let x = {! • !} in zero",
        "ℕ",
        Status::HasHoles,
    ),
    ("abbrev t : ℕ\nt = (•) zero", "suc", Status::Admitted),
    ("abbrev t : ℕ\nt = (•).0", "pair", Status::Admitted),
    ("abbrev t : ℕ\nt = (•).get", "wrapped", Status::Admitted),
    (
        "abbrev t : ℕ\nt = let (x , y) = • in zero",
        "pair",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = (let y = zero in •) in zero",
        "ℕ",
        Status::Admitted,
    ),
    ("abbrev t : ℕ\nt = {! • !} zero", "suc", Status::HasHoles),
    // inside `elim`, `coe`, `hcom`, a system, a path's application and `rw`
    (
        "abbrev t : ℕ\nt = elim • [ zero ↦ zero | suc m ↦ zero ]",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = elim {! • !} [ zero ↦ zero | suc m ↦ zero ]",
        "zero",
        Status::HasHoles,
    ),
    (
        "abbrev t : ℕ\nt = elim zero as • [ zero ↦ zero | suc m ↦ zero ]",
        "λ _. ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = elim zero [ zero ↦ • | suc m ↦ zero ]",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = coe 0 1 (j. ℕ) •",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = coe 0 1 (j. •) zero",
        "ℕ",
        Status::Admitted,
    ),
    ("abbrev t : ℕ\nt = hcom 0 1 • [ ]", "zero", Status::Admitted),
    (
        "abbrev t : (i : 𝕀) → ℕ\nt i = hcom 0 1 zero [ i = 0 ↦ j. • ]",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : (i : 𝕀) → [ i = 0 ] → ℕ\nt i = [ i = 0 ↦ • ]",
        "zero",
