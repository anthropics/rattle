// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lower bound on a level parameter, `{h ≥ ℓ + 1}` (spec §4.11).

use super::modules::run_as;
use crate::elab::error::ElabErrorKind as EK;
use crate::session::Status;

const LOW: &str = "\
pub record As {a b} (M : Type a) : Type (a ⊔ (b + 1)) where
  pub holds : M → Type b

pub data Id {a} {A : Type a} (x : A) : A → Type a where
  same : Id x x

pub F {ℓ (h ≥ ℓ + 1)} : {M : Type (ℓ + 1)} → As {ℓ + 1, h} M → As {ℓ + 1, h} M
F P = P

pub F_id {ℓ (h ≥ ℓ + 1)} : {M : Type (ℓ + 1)} (P : As {ℓ + 1, h} M) → Path (As {ℓ + 1, h} M) (F P) P
unfolding F
F_id P = λ _. P
";

/// The last declaration of `text`, read in a module that imports [`LOW`].
fn last(text: &str) -> crate::session::DeclReport {
    let text = format!("from lib.Low use As, Id, same, F, F_id\n\n{text}");
    let mut c = run_as(&[("lib.Low", LOW)], "lib.App", &text);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    c.decls.pop().expect("a declaration")
}

/// A use is found at the bound and above it, is one term however the level is written, and is refused below the bound.
#[test]
fn a_use_finds_the_level_from_the_bound_up() {
    let over = |levels: &str, at: &str, result: &str, body: &str| {
        let its = format!("As {{ℓ + 1, {at}}} M");
        let result = result.replace('#', &its);
        last(&format!(
            "t {levels} : {{M : Type (ℓ + 1)}} (P : {its}) → {result}\nt P = {body}\n"
        ))
    };
    for (levels, at) in [
        ("{ℓ}", "ℓ + 1"),
        ("{ℓ}", "ℓ + 3"),
        ("{ℓ ν}", "ν ⊔ (ℓ + 1)"),
        ("{ℓ (h ≥ ℓ + 1)}", "h"),
    ] {
        for (result, body) in [
            ("#", "F (F P)"),
            ("Id (F {ℓ, _} P) (F P)", "same"),
            ("Path (#) (F (F P)) P", "rw F_id (F_id P)"),
            ("Path (#) (F (F P)) P", "simp F_id"),
            ("Path (#) (F P) P", "search F_id"),
        ] {
            let t = over(levels, at, result, body);
            assert_eq!(t.status, Status::Admitted, "{at} {body}: {:?}", t.errors);
        }
    }
    let t = over("{ℓ}", "ℓ + 1", "Id (F {ℓ, 0} P) (F {ℓ, ℓ + 1} P)", "same");
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    for (levels, at) in [("{ℓ}", "ℓ"), ("{ℓ ν}", "ν")] {
        let t = over(levels, at, "#", "F P");
        assert_eq!(t.errors[0].kind, EK::TypeMismatch, "{at}");
    }
}

/// A `use` line passes a bounded level as a term would, and a `mod … where` line may have a bound too.
#[test]
fn a_use_line_passes_the_join() {
    let low = "mod Low {a (b ≥ a + 1)} where\n\npub K : Type b → Type b\nK A = A\n";
    let app = "from lib.Low {0, 0} use K\nuse lib.Low\n\n\
               data Same {l} {A : Type l} (x : A) : A → Type l where\n  same : Same x x\n\n\
               at_the_bound : Same K (Low.K {0, 1})\nat_the_bound = same\n\n\
               mod _ {h ≥ 2} where\n  from lib.Low {h, 0} use K as Kh\n\n  \
               passed : Same Kh (Low.K {h, h + 1})\n  passed = same\n";
    let c = run_as(&[("lib.Low", low)], "lib.App", app);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    for d in &c.decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
}

/// A tactic finds a lemma's bounded level where only the universe of a type or a record's level shows it.
#[test]
fn a_tactic_finds_a_bounded_level_in_a_type() {
    let law = "record Fix {k} (A : Type k) (f : A → A) : Type k where\n  at : A\n  is : Path A (f at) at\n\n\
               law {h ≥ 1} : {A : Type h} (f : A → A) (L : Fix A f) → Path A (f L.at) L.at\nlaw f L = L.is\n\n";
    for tactic in ["rw", "simp"] {
        for (level, admitted) in [(0, false), (1, true), (3, true)] {
            let t = last(&format!(
                "{law}t : (A : Type {level}) (f : A → A) (L : Fix A f) → Path A (f L.at) L.at\nt A f L = {tactic} (law, L)\n"
            ));
            assert_eq!(t.status == Status::Admitted, admitted, "{tactic} {level}");
        }
