















                "{law}t : (A : Type {level}) (f : A → A) (L : Fix A f) → Path A (f L.at) L.at\nt A f L = {tactic} (law, L)\n"
               at_the_bound : Same K (Low.K {0, 1})\nat_the_bound = same\n\n\
               data Same {l} {A : Type l} (x : A) : A → Type l where\n  same : Same x x\n\n\
               law {h ≥ 1} : {A : Type h} (f : A → A) (L : Fix A f) → Path A (f L.at) L.at\nlaw f L = L.is\n\n";
               mod _ {h ≥ 2} where\n  from lib.Low {h, 0} use K as Kh\n\n  \
               passed : Same Kh (Low.K {h, h + 1})\n  passed = same\n";
             pub law : (x : One {{h}}) → Path N (f x) z\nunfolding f\nlaw x = λ _. z\n"
             t : (y : One {{v}}) → Path N (P.f y) (B.f (record {{}}))\nt y = simp ({list})\n"
            "f {{l (h ≥ l)}} : {takes} → Type 1\nf A B = Type 0\n\nt : Type 1\nt = f (Type 0) (Type 0)\n"
            "mod App {{v}} where\nfrom lib.Base use One, N\nuse lib.B {{v}} as B\nuse lib.P {{v}} as P\n\n\
            "mod {name} {{{line}}} where\nfrom lib.Base use One, N, z\n\npub f : One {{h}} → N\nf x = z\n\n\
            "mutual\n  data A {h ≥ 1} : Type h where\n  data B {h ≥ 2} : Type h where\n",
            "t {levels} : {{M : Type (ℓ + 1)}} (P : {its}) → {result}\nt P = {body}\n"
            "t {{ℓ (h ≥ ℓ + 1)}} : (M : Type (ℓ + 1)) (P : As {{ℓ + 1, h}} M) → Type h\nt M P = {body}\n"
            ("#", "F (F P)"),
            ("Id (F {ℓ, _} P) (F P)", "same"),
            ("Path (#) (F (F P)) P", "rw F_id (F_id P)"),
            ("Path (#) (F (F P)) P", "simp F_id"),
            ("Path (#) (F P) P", "search F_id"),
            ));
            assert_eq!(t.status == Status::Admitted, admitted, "{tactic} {level}");
            assert_eq!(t.status, Status::Admitted, "{at} {body}: {:?}", t.errors);
            EK::TypeMismatch,
            let t = last(&format!(
            let t = over(levels, at, result, body);
         f {(q ≥ 1) (p ≥ 2)} : (U {q ⊔ 2} → U {p}) → (U {p} → U {q}) → U {p} → Type 1\nf x y z = Type 0\n\n\
         t : U {3} → Type 1\nt z = f (λ x. x) (λ x. x) z\n",
        "data U {a} : Type a where\n\n\
        "mod _ {h ≥ 1} where\n  data W : Type h where\n    mk : W\n\n  g : W\n  g = mk\n\n  t : Id (search g) g\n  t = same\n",
        "record U {a} : Type a where\n\nboth {(a ≥ 1) (b ≥ 1)} : Type a → Type b → Type (a ⊔ b)\nboth A B = A × B\n\nt : Type 1\nt = both U U\n",
        (
        ("t {(h ≥ k) k} : Type 1\nt = Type 0\n", EK::Scope),
        ("t {h ≥ _} : Type 1\nt = Type 0\n", EK::Scope),
        ("t {h ≥ h + 1} : Type 1\nt = Type 0\n", EK::Scope),
        ("{ℓ (h ≥ ℓ + 1)}", "h"),
        ("{ℓ ν}", "ν ⊔ (ℓ + 1)"),
        ("{ℓ}", "ℓ + 1"),
        ("{ℓ}", "ℓ + 3"),
        )
        ))
        ))
        ));
        ),
        );
        ] {
        assert_eq!(c.decls[0].status, Status::Admitted, "{list}");
        assert_eq!(cst.leaves_that_may_pass(&src, &toks).len(), moves);
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        assert_eq!(last(text).errors[0].kind, kind, "{text}");
        assert_eq!(t.errors[0].kind, EK::TypeMismatch, "{at}");
        assert_eq!(t.status, Status::Admitted, "{takes}: {:?}", t.errors);
        for (level, admitted) in [(0, false), (1, true), (3, true)] {
        for (result, body) in [
        format!(
        last(&format!(
        last(&format!(
        let (toks, cst) = crate::parse_file(&src, stack).expect("parses");
        let app = format!(
        let c = run_as(&modules, "lib.App", &app);
        let its = format!("As {{ℓ + 1, {at}}} M");
        let result = result.replace('#', &its);
        let src = format!("mod M {line} where\npub from lib.Low {{a, b}} use K\n");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let t = last(&format!(
        let t = over(levels, at, "#", "F P");
        }
        }
    );
    );
    );
    // (their join is no more than each bound)
    ] {
    ] {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(shown.contains("P : As {ℓ + 1, h} M"), "{shown}");
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    assert_eq!(with("?").goals[0].goal_text(), "Type h");
    c.decls.pop().expect("a declaration")
    for (levels, at) in [
    for (levels, at) in [("{ℓ}", "ℓ"), ("{ℓ ν}", "ν")] {
    for (line, moves) in [("{a b}", 0), ("{a (b ≥ a + 1)}", 1)] {
    for (text, kind) in [
    for d in &c.decls {
    for list in ["B.law, P.law", "P.law, B.law"] {
    for tactic in ["rw", "simp"] {
    for takes in ["Type (h ⊔ 1) → Type l", "Type l → Type (h ⊔ 1)"] {
    let (bounded, plain) = (module("B", "h ≥ 1"), module("P", "h"));
    let app = "from lib.Low {0, 0} use K\nuse lib.Low\n\n\
    let base = "pub record One {a} : Type a where\n\npub data N : Type 0 where\n  z : N\n";
    let c = run_as(&[("lib.Low", low)], "lib.App", app);
    let law = "record Fix {k} (A : Type k) (f : A → A) : Type k where\n  at : A\n  is : Path A (f at) at\n\n\
    let low = "mod Low {a (b ≥ a + 1)} where\n\npub K : Type b → Type b\nK A = A\n";
    let module = |name: &str, line: &str| {
    let modules = [("lib.Base", base), ("lib.B", &bounded), ("lib.P", &plain)];
    let mut c = run_as(&[("lib.Low", LOW)], "lib.App", &text);
    let over = |levels: &str, at: &str, result: &str, body: &str| {
    let shown = with("?").goals[0].context_text();
    let t = last(
    let t = last(
    let t = last(
    let t = over("{ℓ}", "ℓ + 1", "Id (F {ℓ, 0} P) (F {ℓ, ℓ + 1} P)", "same");
    let text = format!("from lib.Low use As, Id, same, F, F_id\n\n{text}");
    let with = |body: &str| {
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
  pub holds : M → Type b
  same : Id x x
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A lower bound on a level parameter, `{h ≥ ℓ + 1}` (spec §4.11).
/// A `use` line passes a bounded level as a term would, and a `mod … where` line may have a bound too.
/// A bound names earlier parameters alone and has no blank, and the members of a `mutual` block share theirs.
/// A goal writes the parameter by its name, and reads back.
/// A module that passes a bounded level on has to be applied, so it is no way to the item at any level.
/// A tactic finds a lemma's bounded level where only the universe of a type or a record's level shows it.
/// A use is found at the bound and above it, is one term however the level is written, and is refused below the bound.
/// The last declaration of `text`, read in a module that imports [`LOW`].
/// Two bounded levels that wait for each other are given one join.
/// Two lemmas that are passed one level, and of which one has a bound, each stand at their own levels.
/// What is found does not hang on the order of the arguments, and a block's own items are one term however they are reached.
const LOW: &str = "\
F P = P
F_id P = λ _. P
fn a_goal_writes_the_parameter_alone() {
fn a_lemma_does_not_get_the_bound_of_another() {
fn a_line_that_passes_a_bounded_level_moves_it() {
fn a_tactic_finds_a_bounded_level_in_a_type() {
fn a_use_finds_the_level_from_the_bound_up() {
fn a_use_line_passes_the_join() {
fn last(text: &str) -> crate::session::DeclReport {
fn the_order_of_the_arguments_does_not_matter() {
fn two_bounded_levels_that_are_one() {
fn what_is_no_bound_is_refused() {
pub data Id {a} {A : Type a} (x : A) : A → Type a where
pub F {ℓ (h ≥ ℓ + 1)} : {M : Type (ℓ + 1)} → As {ℓ + 1, h} M → As {ℓ + 1, h} M
pub F_id {ℓ (h ≥ ℓ + 1)} : {M : Type (ℓ + 1)} (P : As {ℓ + 1, h} M) → Path (As {ℓ + 1, h} M) (F P) P
pub record As {a b} (M : Type a) : Type (a ⊔ (b + 1)) where
unfolding F
use crate::elab::error::ElabErrorKind as EK;
use crate::session::Status;
use super::modules::run_as;
}
}
}
}
}
}
}
}
}
}
