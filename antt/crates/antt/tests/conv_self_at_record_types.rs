// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparing a folded application of a definition with a second evaluation of ITSELF at a RECORD
//! type must cost one walk of its spine, not one per leaf field of the record (which compounds for
//! a record-valued argument inside that spine: k fields nested n deep was kⁿ walks —
//! a clause of the cubical library compared with itself at
//! `◌≃◌` cost 7.45 M steps). η at a record adds a frame to a glued node for free, so conversion used
//! to project both sides field by field before the two nodes' one head was ever looked at; now two
//! glued nodes with ONE head at a record type with fields meet the unfolding regime first (conv.rs
//! `at_record`). The shape below is that note's library-free reproducer: a 3-field record of
//! functions, a definition `step3` over it nested 6 deep, in a clause with a Σ PATTERN — which the
//! clause compiler confirms by comparing the built term with a second evaluation of itself (its
//! matches §13) — against the same nest over a ONE-leaf type (a function), where η never multiplied
//! anything: 18,245 elaboration steps against 470 without the rule, 448 against 470 with it.

/// `stepₖ` nested `n` deep over the second component of a Σ-pattern, k = 1 (a function) and 3.
fn source(n: usize) -> String {
    let nest = |step: &str, n: usize| {
        let mut s = String::from("r");
        for _ in 0..n {
            s = format!("{step} {{ℓ}} A ({s})");
        }
        s
    };
    [
        "abbrev R3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "R3 A = (f : A → A) × ((g : A → A) × (A → A))".to_string(),
        "abbrev step3 {ℓ} : (A : Type ℓ) → (r : R3 {ℓ} A) → R3 {ℓ} A".to_string(),
        "step3 A r = (λ x. r.0 x , (λ x. r.1.0 x , λ x. r.1.1 x))".to_string(),
        "abbrev step1 {ℓ} : (A : Type ℓ) → (r : A → A) → (A → A)".to_string(),
        "step1 A r = λ x. r x".to_string(),
        "abbrev W3 {ℓ} : Type (ℓ + 1)".to_string(),
        "W3 = (A : Type ℓ) × R3 {ℓ} A".to_string(),
        "abbrev W1 {ℓ} : Type (ℓ + 1)".to_string(),
        "W1 = (A : Type ℓ) × (A → A)".to_string(),
        "abbrev s1 {ℓ} : (w : W1 {ℓ}) → (w.0 → w.0)".to_string(),
        format!("s1 (A , r) = {}", nest("step1", n)),
        "abbrev s3 {ℓ} : (w : W3 {ℓ}) → R3 {ℓ} w.0".to_string(),
