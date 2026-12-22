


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
            (d.steps.elaboration, d.steps.kernel)
            );
            assert_eq!(
            let d = checked
            s = format!("{step} {{ℓ}} A ({s})");
        "a 3-field record value against itself costs far more than a function against itself: s3 {s3:?}, s1 {s1:?} (elaboration, kernel) steps"
        "abbrev R3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "abbrev s1 {ℓ} : (w : W1 {ℓ}) → (w.0 → w.0)".to_string(),
        "abbrev s3 {ℓ} : (w : W3 {ℓ}) → R3 {ℓ} w.0".to_string(),
        "abbrev step1 {ℓ} : (A : Type ℓ) → (r : A → A) → (A → A)".to_string(),
        "abbrev step3 {ℓ} : (A : Type ℓ) → (r : R3 {ℓ} A) → R3 {ℓ} A".to_string(),
        "abbrev W1 {ℓ} : Type (ℓ + 1)".to_string(),
        "abbrev W3 {ℓ} : Type (ℓ + 1)".to_string(),
        "R3 A = (f : A → A) × ((g : A → A) × (A → A))".to_string(),
        "step1 A r = λ x. r x".to_string(),
        "step3 A r = (λ x. r.0 x , (λ x. r.1.0 x , λ x. r.1.1 x))".to_string(),
        "W1 = (A : Type ℓ) × (A → A)".to_string(),
        "W3 = (A : Type ℓ) × R3 {ℓ} A".to_string(),
        (steps("s1"), steps("s3"))
        + "\n"
        for _ in 0..n {
        format!("s1 (A , r) = {}", nest("step1", n)),
        format!("s3 (A , r) = {}", nest("step3", n)),
        let checked = antt_elab::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let mut s = String::from("r");
        let steps = |n: &str| {
        s
        s3.0 <= 2 * s1.0 && s3.0 < 5_000,
        }
        };
    );
    .join("\n")
    [
    ]
    assert!(
    eprintln!("s1 {s1:?} (elaboration, kernel), s3 {s3:?}");
    let (s1, s3) = antt_terms::with_large_stack(move |_| {
    let nest = |step: &str, n: usize| {
    let src = source(6);
    });
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `at_record`). The shape below is that note's library-free reproducer: a 3-field record of
//! `◌≃◌` cost 7.45 M steps). η at a record adds a frame to a glued node for free, so conversion used
//! a clause of the cubical library compared with itself at
//! a record-valued argument inside that spine: k fields nested n deep was kⁿ walks —
//! anything: 18,245 elaboration steps against 470 without the rule, 448 against 470 with it.
//! clause compiler confirms by comparing the built term with a second evaluation of itself (its
//! Comparing a folded application of a definition with a second evaluation of ITSELF at a RECORD
//! functions, a definition `step3` over it nested 6 deep, in a clause with a Σ PATTERN — which the
//! glued nodes with ONE head at a record type with fields meet the unfolding regime first (conv.rs
//! matches §13) — against the same nest over a ONE-leaf type (a function), where η never multiplied
//! to project both sides field by field before the two nodes' one head was ever looked at; now two
//! type must cost one walk of its spine, not one per leaf field of the record (which compounds for
/// `stepₖ` nested `n` deep over the second component of a Σ-pattern, k = 1 (a function) and 3.
fn a_definition_against_itself_at_a_record_type_costs_one_spine_walk_not_one_per_field() {
fn source(n: usize) -> String {
}
}
