








                "{n}: {:?}",
                .decls
                .find(|d| d.name == n)
                .iter()
                .unwrap_or_else(|| panic!("{n} is not in the report"));
                antt_elab::session::Status::Admitted,
                d.errors
                d.status,
            (d.steps.elaboration, d.steps.kernel)
            );
            assert_eq!(
            let d = checked
        "a definition-headed path in a Σ over a V type against itself costs far more than under a variable head: self {self_:?}, ctrl {ctrl:?} (elaboration, kernel) steps"
        (steps("self"), steps("ctrl"))
        let checked = antt_elab::session::check_file(SRC, antt_terms::StackBudget::UNLIMITED);
        let steps = |n: &str| {
        self_.0 <= 2 * ctrl.0 && self_.1 <= 2 * ctrl.1 && self_.1 < 20_000,
        };
    );
    assert!(
    const SRC: &str = r#"
    eprintln!("self {self_:?} (elaboration, kernel), ctrl {ctrl:?}");
    let (self_, ctrl) = antt_terms::with_large_stack(|_| {
    });
"#;
#[test]
-- a path in hP: the V type, and IsProp carried along it by coercion (real Kan content)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Comparing a value with a second evaluation of ITSELF at a Kan former must not cost that value's
//! Kan normalization.
/// reach a V type), not thirty times more. The elaborator's count and the kernel's are both bounded.
/// The surface-language shape of hProp-isSet: a definition-headed path in a
/// what the same comparison costs under a VARIABLE head of the same type (whose components never
/// Σ-type over the universe, V type first, Kan content second, against itself — must cost about
abbrev Contr : (C : Type 0) → Type 0
abbrev ctrl : (c : (A B : Type 0) (e : Eqv A B) (pA : IsProp A) → Path {1} hP (A, pA) (B, coe 0 1 (j. IsProp (V j A B e)) pA)) (A B : Type 0) (e : Eqv A B) (pA : IsProp A) → Path {1} (Path {1} hP (A, pA) (B, coe 0 1 (j. IsProp (V j A B e)) pA)) (c A B e pA) (c A B e pA)
abbrev Eqv : (A B : Type 0) → Type 0
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
abbrev hP : Type 1
abbrev line : (A B : Type 0) (e : Eqv A B) (pA : IsProp A) → Path {1} hP (A, pA) (B, coe 0 1 (j. IsProp (V j A B e)) pA)
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev self : (A B : Type 0) (e : Eqv A B) (pA : IsProp A) → Path {1} (Path {1} hP (A, pA) (B, coe 0 1 (j. IsProp (V j A B e)) pA)) (line A B e pA) (line A B e pA)
Contr C = (c : C) × ((x : C) → Path {0} C x c)
ctrl c A B e pA = λ k. c A B e pA
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))
Fib A B f b = (a : A) × Path {0} B (f a) b
fn a_path_in_a_sigma_over_a_v_type_against_itself_costs_what_a_variable_headed_one_costs() {
hP = (P : Type 0) × IsProp P
line A B e pA = λ i. (V i A B e, coe 0 i (j. IsProp (V j A B e)) pA)
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
self A B e pA = λ k. line A B e pA
}
