





                    assert_eq!(antt_facade::binders(&format!("λ {name}. {name}")).get(0), name);
                for _ in 0..100 {
                let name = format!("x{index}");
                }
            "(elim (f (a)) [\n None ↦ (⊤)\n])",
            "elim (f a) [ None ↦ ⊤ ]",
            scope.spawn(move || {
            });
        "(f a).b",
        "(f ≡ g) a",
        "(x : A) × P",
        "f a ≡ b",
        "P × Q ⊎ R",
        (
        ("(_ : A) (_ : B) → P × Q", "A → (b : B) → ((P) × (Q))"),
        ("f λ x. x", "f {l} (λ y. y)"),
        ("m.f a (g b)", "((m).f (a)) ((g) b)"),
        ("P × Q × R", "P × (Q × R)"),
        ("λ _ _. ⊤", "(λ (a : ℕ). -- always\n  λ b. (⊤))"),
        ),
        assert_eq!(Parsed::new(one), Parsed::new(other));
        assert_eq!(Parsed::new(text).kind(0), 0, "{text}");
        assert_ne!(Parsed::new(one).kind(0), 0, "{one}");
        for index in 0..8 {
        }
    ] {
    ] {
    assert!(antt_facade::binds_elsewhere("λ «x» y. y", "x", 1));
    assert_eq!(antt_facade::arguments("m.«f» a", "m.f", 0).get(0), "a");
    assert_eq!(antt_facade::arguments("partial a", "total", 0).count(), 0);
    assert_eq!(antt_facade::arguments("«total» a b", "total", 1).get(0), "b");
    assert_eq!(Parsed::new("f x (λ x. x) x"), Parsed::new("f x (λ y. y) x"));
    assert_ne!(Parsed::new("λ Unit. Unit"), Parsed::new("λ _. Unit"));
    for (one, other) in [
    for text in [
    std::thread::scope(|scope| {
    }
    }
    });
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn a_binder_hides_a_name_only_in_its_scope() {
fn an_escaped_name_is_found_by_its_spelling() {
fn an_operator_hides_the_form() {
fn spelling_leaves_no_trace() {
fn threads_parse_side_by_side() {
use antt_facade::Parsed;
}
}
}
}
}
