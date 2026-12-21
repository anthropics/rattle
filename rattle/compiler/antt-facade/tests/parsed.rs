// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use antt_facade::Parsed;

#[test]
fn spelling_leaves_no_trace() {
    for (one, other) in [
        ("λ _ _. ⊤", "(λ (a : ℕ). -- always\n  λ b. (⊤))"),
        ("m.f a (g b)", "((m).f (a)) ((g) b)"),
        ("f λ x. x", "f {l} (λ y. y)"),
        ("(_ : A) (_ : B) → P × Q", "A → (b : B) → ((P) × (Q))"),
        ("P × Q × R", "P × (Q × R)"),
        (
            "elim (f a) [ None ↦ ⊤ ]",
            "(elim (f (a)) [\n None ↦ (⊤)\n])",
        ),
    ] {
        assert_ne!(Parsed::new(one).kind(0), 0, "{one}");
        assert_eq!(Parsed::new(one), Parsed::new(other));
    }
}

#[test]
fn a_binder_hides_a_name_only_in_its_scope() {
    assert_ne!(Parsed::new("λ Unit. Unit"), Parsed::new("λ _. Unit"));
    assert_eq!(Parsed::new("f x (λ x. x) x"), Parsed::new("f x (λ y. y) x"));
}

#[test]
fn an_operator_hides_the_form() {
    for text in [
