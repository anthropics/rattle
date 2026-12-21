// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `mutual` block of functions unfolds as a whole (spec §4.14): one symbol, every member sealed under it, what is
//! said of bodies said of the block.

use crate::session::{Checked, Fault, FaultAt, Status, check_file, check_file_with_fault};
use antt_terms::globals::DefBody;
use antt_terms::syntax::Tm;

/// ℕ, paths with `refl`, the two sorts `E` and `O` of one mutual signature, and an abstract `double`.
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\nmutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n";

/// `{marks}mutual`, then `line`, then two functions `{p}E` and `{p}O` that call each other.
fn block(marks: &str, line: &str, p: &str) -> String {
    format!(
        "{marks}mutual\n{line}  {p}E : E → ℕ\n  {p}E ez = zero\n  {p}E (es o) = suc ({p}O o)\n  {p}O : O → ℕ\n  {p}O (os e) = suc ({p}E e)\n"
    )
}

fn run(text: String) -> Checked {
    antt_terms::with_large_stack(move |_| {
        check_file(&format!("{PRE}{text}"), antt_terms::StackBudget::UNLIMITED)
    })
}

/// The declarations that are not admitted, each with its first error's words.
fn refused(c: &Checked) -> Vec<(String, String)> {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .map(|d| {
            let words = d.errors.first().map(|e| e.message.finding());
            (d.name.clone(), words.unwrap_or_default())
        })
        .collect()
}

/// The kernel gets ONE symbol for the block, named after all its functions and bounded by what the block's line names. Each function is a
/// sealed constant whose face is that symbol, over a definition of its own that holds its body.
#[test]
fn a_block_has_one_symbol_and_each_function_is_sealed_under_it() {
    let c = run(block("", "  unfolding double\n", "d"));
    assert_eq!(refused(&c), []);
    let (g, ts) = (&c.globals, c.globals.terms());
    let item = |n: &str| g.lookup(&super::own(n)).unwrap_or_else(|| panic!("no {n}"));
    let symbol = item("@{dE,dO}");
    let DefBody::Symbol(bound) = g.def(symbol).expect("admitted").body else {
        panic!("no symbol")
    };
    assert_eq!(ts.get(bound), Tm::CofSym(item("@{double}")));
    for f in ["dE", "dO"] {
        let sealed = g.def(item(f)).expect("admitted");
        assert_eq!(sealed.body, DefBody::Sealed, "{f}");
        let Tm::SubTy(_, face, _) = ts.get(sealed.ty) else {
            panic!("{f} has no face")
        };
        assert_eq!(ts.get(face), Tm::CofSym(symbol), "{f}");
        assert!(g.def(item(&format!("{f}.@unfolding"))).is_some());
        assert!(
            g.lookup(&super::own(&format!("@{{{f}}}"))).is_none(),
            "{f} has a symbol of its own"
        );
    }
}

/// To name either function on a line unfolds both, and what the block's own line names. With no line a function is stuck, and the refusal
/// names the whole block.
#[test]
fn to_name_one_function_unfolds_the_block() {
    let lemma =
        |name: &str, line: &str, claim: &str| format!("{name} : {claim}\n{line}{name} = refl\n");
    let d = block("", "  unfolding double\n", "d");
    let c = run(format!(
        "{d}{}{}{}{}",
        lemma("by-e", "unfolding dE\n", "dO (os ez) ≡ suc zero"),
        lemma("by-o", "unfolding dO\n", "dE (es (os ez)) ≡ suc (suc zero)"),
        lemma(
            "through",
            "unfolding dO\n",
            "double (suc zero) ≡ suc (suc zero)"
        ),
        lemma("stuck", "", "dE ez ≡ zero"),
    ));
    let refused = refused(&c);
    let [(name, words)] = &refused[..] else {
        panic!("{refused:?}")
    };
    assert_eq!(name, "stuck");
    assert!(
        words.contains("`dE` (which belongs to the `mutual` block of `dE` and `dO`"),
        "{words}"
    );
}

/// Only a function of the block is said to belong to it. An `abbrev` whose line names a block's function has the block's symbol for its
/// face, and is no member.
#[test]
fn what_merely_unfolds_a_block_is_not_said_to_belong_to_it() {
    let c = run(format!(
        "{}abbrev k : ℕ\nunfolding dE\nk = dE ez\n\nstuck : k ≡ zero\nstuck = refl\n",
        block("", "", "d")
    ));
    let refused = refused(&c);
    let [(name, words)] = &refused[..] else {
        panic!("{refused:?}")
    };
    assert_eq!(name, "stuck");
    assert!(words.contains("`k` does not unfold here"), "{words}");
    assert!(!words.contains("belongs to"), "{words}");
}

/// `abbrev mutual`: no symbol. With no line the functions are ordinary definitions; with one they unfold exactly where what it names does.
#[test]
fn an_abbreviation_block_has_no_symbol() {
    let c = run(format!(
        "{}{}plain : aE (es (os ez)) ≡ suc (suc zero)\nplain = refl\n\
         with : bE (es (os ez)) ≡ suc (suc zero)\nunfolding double\nwith = refl\n\
         without : bE (es (os ez)) ≡ suc (suc zero)\nwithout = refl\n",
        block("abbrev ", "", "a"),
        block("abbrev ", "  unfolding double\n", "b"),
    ));
    let names: Vec<String> = refused(&c).into_iter().map(|r| r.0).collect();
    assert_eq!(names, ["without"]);
    let g = &c.globals;
    let body = |n: &str| &g.def(g.lookup(&super::own(n)).expect(n)).expect(n).body;
    assert!(
        matches!(body("aE"), DefBody::Checked(_)),
        "{:?}",
        body("aE")
    );
    assert_eq!(*body("bE"), DefBody::Sealed);
    for s in ["@{aE,aO}", "@{bE,bO}"] {
        assert!(g.lookup(&super::own(s)).is_none(), "{s}");
    }
}

/// What is said of bodies is said of the block, once, at its head. Each misplacement is refused in words, on a function of the block, and the
/// file goes on.
#[test]
fn a_mark_or_a_line_in_the_wrong_place_is_refused() {
    let member = |mark: &str, under: &str| {
        block("", "", "x").replace("  xE : E → ℕ\n", &format!("  {mark}xE : E → ℕ\n{under}"))
    };
    let data = |marks: &str, line: &str| {
        format!(
            "{marks}mutual\n{line}  data xE : Type 0 where\n    p : xE\n    q : Q → xE\n  data Q : Type 0 where\n    r : xE → Q\n"
        )
    };
    let late = block("", "", "x").replace("  xO : O → ℕ\n", "  unfolding double\n  xO : O → ℕ\n");
    for (text, words) in [
        (
            member("unfoldable ", ""),
            "`unfoldable` stands on the block (`unfoldable mutual`) and not on a member",
        ),
        (
            member("abbrev ", ""),
            "`abbrev` stands on the block (`abbrev mutual`) and not on a member",
        ),
        (
            member("", "  unfolding double\n"),
            "it has one `unfolding` line, which comes first inside the block",
        ),
        (
            late,
            "it has one `unfolding` line, which comes first inside the block",
        ),
        (
            data("unfoldable ", ""),
            "holds only data types, which have no body to unfold: remove `unfoldable`",
        ),
        (
            data("abbrev ", ""),
            "holds only data types, which have no body to unfold: remove `abbrev`",
        ),
        (
            data("", "  unfolding double\n"),
            "holds only data types, which have no body to unfold: remove `unfolding`",
        ),
        (
            block("", "  unfolding xO\n", "x"),
            "`xO` is a function of the `mutual` block that this line belongs to",
        ),
        (
