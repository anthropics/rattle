


                        "{n} is not in the report (stopped: {:?}; declarations: {:?})",
                        checked.decls.iter().map(|d| &d.name).collect::<Vec<_>>()
                        checked.stopped,
                    )
                    panic!(
                "{n}: {:?}",
                .decls
                .find(|d| d.name == n)
                .iter()
                .unwrap_or_else(|| {
                antt_elab::session::Status::Admitted,
                d.errors
                d.status,
                });
            "abbrev t1 {{ℓ}} : (A : Type ℓ) → (p q : P1 {{ℓ}} A) → {} ≡ {}",
            "abbrev t3 {{ℓ}} : (A : Type ℓ) → (p q : P3 {{ℓ}} A) → {} ≡ {}",
            "std.AliasIntoRecord",
            &mut antt_elab::session::ProjectModules::new(project, 0),
            &src,
            (d.steps.elaboration, d.steps.kernel)
            );
            .unwrap_or_else(|e| panic!("lib's project file: {e}"));
            antt_elab::session::CheckOptions::on(stack),
            assert_eq!(
            formula("C")
            formula("C'"),
            formula("K")
            formula("K'"),
            let d = checked
            let s2 = format!("{c} {{ℓ}} A ({s}) ({t})");
            s = s2;
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
            t = format!("{c} {{ℓ}} A ({t}) ({s})");
        "abbrev C {ℓ} : (A : Type ℓ) → P3 {ℓ} A → P3 {ℓ} A → P3 {ℓ} A".to_string(),
        "abbrev C' {ℓ} : (A : Type ℓ) → P3 {ℓ} A → P3 {ℓ} A → P3 {ℓ} A".to_string(),
        "abbrev K {ℓ} : (A : Type ℓ) → P1 {ℓ} A → P1 {ℓ} A → P1 {ℓ} A".to_string(),
        "abbrev K' {ℓ} : (A : Type ℓ) → P1 {ℓ} A → P1 {ℓ} A → P1 {ℓ} A".to_string(),
        "abbrev P1 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "abbrev P3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "abbrev R3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "an alias against its definition into a record of three functions costs far more than into a function: t3 {t3:?}, t1 {t1:?} (elaboration, kernel) steps"
        "C A p q = λ y. (λ x. (p y).0 ((q y).0 x) , (λ x. (p y).1.0 ((q y).1.0 x) , λ x. (p y).1.1 ((q y).1.1 x)))".to_string(),
        "C' A p q = C {ℓ} A p q".to_string(),
        "from std.Path use ◌≡◌, refl".to_string(),
        "K A p q = λ y. λ x. p y (q y x)".to_string(),
        "K' A p q = K {ℓ} A p q".to_string(),
        "P1 A = A → (A → A)".to_string(),
        "P3 A = A → R3 {ℓ} A".to_string(),
        "R3 A = (f : A → A) × ((g : A → A) × (A → A))".to_string(),
        "t1 A p q = refl".to_string(),
        "t3 A p q = refl".to_string(),
        (steps("t1"), steps("t3"))
        ),
        ),
        );
        + "\n"
        // a module of lib/ that exists only in memory: its import resolves against lib's project
        for _ in 0..depth {
        format!(
        format!(
        let (mut s, mut t) = ("p".to_string(), "q".to_string());
        let checked = antt_elab::session::check_with(
        let project =
        let project = antt_elab::project::Project::read(&project)
        let steps = |n: &str| {
        s
        t3.0 <= 2 * t1.0 && t3.1 <= 2 * t1.1 && t3.0 + t3.1 < 40_000,
        }
        };
    );
    .join("\n")
    // `c (… (c p q) …)` nested `depth` deep, the two arguments swapped at each level
    [
    ]
    assert!(
    eprintln!("t1 {t1:?} (elaboration, kernel), t3 {t3:?}");
    let (t1, t3) = antt_terms::with_large_stack(move |stack| {
    let formula = |c: &str| {
    let src = source(6);
    });
    };
 {
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (the seplogic port: one lemma application over assertions — functions into
//! 2,184 — a factor of about 34 for every two levels); with it, 7,789 + 8,619 against 7,916 + 8,808.
//! `HProp` records — cost 27 M kernel steps fieldwise, 16 k with the unfolding regime first). The
//! against the one-leaf formula's 7,916 + 8,808 (at depth four: 27,613 + 27,664 against 2,108 +
//! at a function type into a RECORD of functions must cost one unfolding of the alias and one walk
//! binary "connective" `C` on them and an alias `C' = C`, and a `refl` between a formula nested
//! component is a pair (so one field is itself record-valued), a
//! library's private abbreviation makes against its caller's spelling of the same thing — compared
//! of the spines per node of the formula, not a field-by-field comparison whose every leaf
//! ONE-leaf codomain (`P1 A = A → (A → A)`, connective `K`/`K'`), where nothing fans out. On
//! reconciles the two heads again, each leaf's argument comparison fanning out in turn
//! shape below is library-free: values of `P3 A = A → R3 A`, `R3` a record of three functions nested as a pair whose second
//! six deep written with `C'` and the same formula written with `C`; against the same over a
//! this change's parent the three-leaf formula cost 939,325 elaboration + 940,144 kernel steps
//! Two FOLDED applications with different heads — a definition and an alias of it, the shape a
fn an_alias_against_its_definition_into_a_record_of_functions_costs_one_unfolding_not_a_walk_per_field()
fn source(depth: usize) -> String {
}
}
