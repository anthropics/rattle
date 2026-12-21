// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The clause in front on where a refusal's two sides first differ as antt prints them, and the session's clause on what the two compute to, as data
//! ([`crate::matter::Added::WhereTheSidesDiffer`], [`crate::matter::Added::WhatTheyCompute`]): whatever is compared, the entry says what, and which side each term is.

use super::matter_term::{check, short};

const F: &str = "AFamilyOverTwoNaturalNumbersWithAVeryLongName";
const TWELVE: &str = "suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))";
const THIRTEEN: &str =
    "suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))";

const LONG: &str = "aFunctionOfTwoNaturalNumbersWithAVeryLongNameThatFillsTheLineOfTheMessage";
const ONE: &str = "aLevelWithAVeryLongNameThatTakesSixtyBytesOfTheTextOfTheMessageOne";
const TWO: &str = "aLevelWithAVeryLongNameThatTakesSixtyBytesOfTheTextOfTheMessageTwo";

/// (`ℕ` has a third constructor, without which the closed terms would be shown in digits, which are short.)
fn text() -> String {
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  other : ℕ\n\n\
         data {F} : ℕ → ℕ → Type 0 where\n  mk : (n m : ℕ) → {F} n m\n\n\
         abbrev takes : (n : ℕ) → {F} (suc (suc n)) (suc n) → ℕ\ntakes n p = zero\n\n\
         abbrev types : (n : ℕ) → {F} (suc (suc n)) n → ℕ\ntypes n p = takes n p\n\n\
         abbrev indices : {F} zero ({TWELVE})\nindices = mk zero ({THIRTEEN})\n\n\
         abbrev values : (i : 𝕀) → ℕ [ i = 0 ↦ {TWELVE} | i = 1 ↦ {TWELVE} ]\nvalues = λ i. {THIRTEEN}\n\n\
         infix 5 ◌⊠◌\nabbrev ◌⊠◌ : (i : 𝕀) → (ℕ [ i = 0 ↦ {TWELVE} ]) → ℕ\n◌⊠◌ = λ i n. n\n\n\
         abbrev at-a-subtype : 𝕀 → ℕ\nat-a-subtype = λ i. i ⊠ ({THIRTEEN})\n\n\
         abbrev app3 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ\napp3 x f = zero\n\n\
         abbrev a1 : {F} (suc (suc zero)) zero\na1 = mk _ _\n\n\
         abbrev a2 : ℕ → {F} (suc (suc zero)) (suc zero)\na2 n = mk _ _\n\n\
         abbrev sides : ℕ\nsides = app3 a1 a2\n\n\
         abbrev idn : ℕ → ℕ\nidn n = n\n\n\
         abbrev computed : ℕ\ncomputed = let g : ℕ → ℕ = _ in let r : Id ℕ (g zero) (idn (suc zero)) = refl in let s : Id (ℕ → ℕ) g (λ x. zero) = refl in zero\n\n\
         axiom {LONG} : ℕ → ℕ → ℕ\n\n\
         abbrev sel : ℕ → ℕ → ℕ → ℕ\nsel zero a b = a\nsel (suc k) a b = b\nsel other a b = b\n\n\
         abbrev K : ℕ → (c : ℕ) → Id ℕ c (suc zero) → ℕ\nK x c e = x\n\n\
         abbrev a-late-tube : 𝕀 → ℕ\na-late-tube = λ i. let c : ℕ = _ in K (hcom 0 1 ({LONG} (sel c zero (suc zero)) zero) [ i = 0 ↦ j. {LONG} zero zero ]) c refl\n\n\
         data Listℓ {{ℓ}} (A : Type ℓ) : Type ℓ where\n  nilℓ : Listℓ A\n\n\
         abbrev none {{ℓ}} : {{A : Type ℓ}} → ℕ → Listℓ A\nnone n = nilℓ\n\n\
         data Prod {{ℓ m}} (A : Type ℓ) (B : Type m) : Type (ℓ ⊔ m) where\n  pair : A → B → Prod A B\n\n\
         abbrev need {{ℓ}} : (T : Type ℓ) → T → ℕ\nneed T t = zero\n\n\
         abbrev levels {{{ONE} {TWO}}} : (A : Type (({ONE} + 1) ⊔ ({TWO} + 3))) → (a : A) → ℕ\n\
         levels A a = need {{({ONE} + 1) ⊔ ({TWO} + 2)}} (Prod _ (Listℓ _)) (pair a (none zero))\n"
    )
}

/// Each row: a declaration of [`text`]; what was added to its first error's message, as data; how the message begins. In all but the last nothing was done to the message that is no data.
const ROWS: &[(&str, &str, &str)] = &[
    (
        "types",
        r#"[{"compared":{"form":"types"},"form":"where-the-sides-differ","one":{"is":{"form":"expected"},"term":"AFamilyOverTwoNaturalNumbersWithAVeryLongName (suc (suc n)) (suc n)"},"other":{"is":{"form":"found"},"term":"AFamilyOverTwoNaturalNumbersWithAVeryLongName (suc (suc n)) n"}}]"#,
        "as printed, the two types differ only where one has `(suc n)` (expected), ",
    ),
    (
        "indices",
        r#"[{"compared":{"form":"indices"},"form":"where-the-sides-differ","one":{"is":{"form":"of-the-constructor"},"term":"suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))"},"other":{"is":{"form":"of-the-expected-type"},"term":"suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))"}}]"#,
        "as printed, the two indices differ only where one has `(suc zero)` (the constructor's), ",
    ),
    (
        "values",
        r#"[{"compared":{"form":"values"},"form":"where-the-sides-differ","one":{"is":{"form":"found"},"term":"suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))"},"other":{"is":{"form":"required"},"term":"suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))"}}]"#,
