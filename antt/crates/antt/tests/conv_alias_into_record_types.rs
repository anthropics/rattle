// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two FOLDED applications with different heads — a definition and an alias of it, the shape a
//! library's private abbreviation makes against its caller's spelling of the same thing — compared
//! at a function type into a RECORD of functions must cost one unfolding of the alias and one walk
//! of the spines per node of the formula, not a field-by-field comparison whose every leaf
//! reconciles the two heads again, each leaf's argument comparison fanning out in turn
//! (the seplogic port: one lemma application over assertions — functions into
//! `HProp` records — cost 27 M kernel steps fieldwise, 16 k with the unfolding regime first). The
//! shape below is library-free: values of `P3 A = A → R3 A`, `R3` a record of three functions nested as a pair whose second
//! component is a pair (so one field is itself record-valued), a
//! binary "connective" `C` on them and an alias `C' = C`, and a `refl` between a formula nested
//! six deep written with `C'` and the same formula written with `C`; against the same over a
//! ONE-leaf codomain (`P1 A = A → (A → A)`, connective `K`/`K'`), where nothing fans out. On
//! this change's parent the three-leaf formula cost 939,325 elaboration + 940,144 kernel steps
//! against the one-leaf formula's 7,916 + 8,808 (at depth four: 27,613 + 27,664 against 2,108 +
//! 2,184 — a factor of about 34 for every two levels); with it, 7,789 + 8,619 against 7,916 + 8,808.

fn source(depth: usize) -> String {
    // `c (… (c p q) …)` nested `depth` deep, the two arguments swapped at each level
    let formula = |c: &str| {
        let (mut s, mut t) = ("p".to_string(), "q".to_string());
        for _ in 0..depth {
            let s2 = format!("{c} {{ℓ}} A ({s}) ({t})");
            t = format!("{c} {{ℓ}} A ({t}) ({s})");
            s = s2;
        }
        s
    };
    [
        "from std.Path use ◌≡◌, refl".to_string(),
        "abbrev R3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "R3 A = (f : A → A) × ((g : A → A) × (A → A))".to_string(),
        "abbrev P3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "P3 A = A → R3 {ℓ} A".to_string(),
        "abbrev C {ℓ} : (A : Type ℓ) → P3 {ℓ} A → P3 {ℓ} A → P3 {ℓ} A".to_string(),
        "C A p q = λ y. (λ x. (p y).0 ((q y).0 x) , (λ x. (p y).1.0 ((q y).1.0 x) , λ x. (p y).1.1 ((q y).1.1 x)))".to_string(),
        "abbrev C' {ℓ} : (A : Type ℓ) → P3 {ℓ} A → P3 {ℓ} A → P3 {ℓ} A".to_string(),
        "C' A p q = C {ℓ} A p q".to_string(),
        "abbrev P1 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "P1 A = A → (A → A)".to_string(),
        "abbrev K {ℓ} : (A : Type ℓ) → P1 {ℓ} A → P1 {ℓ} A → P1 {ℓ} A".to_string(),
        "K A p q = λ y. λ x. p y (q y x)".to_string(),
        "abbrev K' {ℓ} : (A : Type ℓ) → P1 {ℓ} A → P1 {ℓ} A → P1 {ℓ} A".to_string(),
        "K' A p q = K {ℓ} A p q".to_string(),
        format!(
            "abbrev t3 {{ℓ}} : (A : Type ℓ) → (p q : P3 {{ℓ}} A) → {} ≡ {}",
            formula("C'"),
            formula("C")
        ),
        "t3 A p q = refl".to_string(),
        format!(
            "abbrev t1 {{ℓ}} : (A : Type ℓ) → (p q : P1 {{ℓ}} A) → {} ≡ {}",
