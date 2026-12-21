// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part of the goal of a call of `search` is a goal of the call's own (spec §4.13, "The parts of a goal"), end to end. (With `omega`: crate antt's
//! `tests/search_omega.rs`.)

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

axiom P : Type 0
axiom Q : Type 0
axiom p : P
axiom q : Q
"#;

/// (status, first error's kind, first error's words, the notes) of the declaration `n`.
fn of(c: &Checked, n: &str) -> (Status, Option<EK>, String, Vec<String>) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    (
        d.status,
        d.errors.first().map(|e| e.kind.clone()),
        (d.errors.first()).map_or_else(String::new, |e| e.words().into_owned()),
        d.notes.iter().map(|(_, m)| m.clone()).collect(),
    )
}

/// The closure is asked "at the call's own goal": so it was asked at no part of a record or a pair. Each of these was refused but `each-by-itself`, which writes `search` at each part.
#[test]
fn what_is_asked_at_the_calls_own_goal_is_asked_at_each_part() {
    let src = format!(
        "{PRE}
by-the-closure : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
by-the-closure x y z e f = search p

each-by-itself : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
each-by-itself x y z e f = (search p, search p)

record Both (x z : ℕ) : Type 0 where
  one : P
  two : x ≡ z

a-declared-record : (x y z : ℕ) → x ≡ y → y ≡ z → Both x z
a-declared-record x y z e f = search p

a-pair-in-a-pair : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × (Q × (z ≡ x))
a-pair-in-a-pair x y z e f = search (p, q)
"
    );
    with(&src, |c| {
        for n in [
            "by-the-closure",
            "each-by-itself",
            "a-declared-record",
            "a-pair-in-a-pair",
        ] {
            let (status, kind, said, notes) = of(c, n);
            assert_eq!(status, Status::Admitted, "{n}: {kind:?} {said}");
            // (written out, the call at the second part makes no use of the list, and is told so; the one call for both does)
            let idle: &[&str] = match n {
                "each-by-itself" => &["`search` made no use of `p`"],
                _ => &[],
            };
            assert_eq!(notes, idle, "{n}");
        }
    });
}

/// Where a part is not proved, the goal's refusal goes on to say which, by the fields that lead to it, and what that part's own searches came to: here, that the closure was asked.
#[test]
fn the_refusal_tells_what_the_parts_own_searches_came_to() {
    let src = format!(
        "{PRE}
the-second : (x y z : ℕ) → x ≡ y → P × (x ≡ z)
the-second x y z e = search p

the-first : (x y z : ℕ) → x ≡ y → (x ≡ z) × P
the-first x y z e = search p

record Both (x z : ℕ) : Type 0 where
  one : P
  two : x ≡ z

two-deep : (x y z : ℕ) → x ≡ y → Q × Both x z
two-deep x y z e = search (p, q)
"
    );
    with(&src, |c| {
        // (the search at `Both x z` itself stops early)
        for (n, goal, part, ways) in [
            ("the-second", "P × x ≡ z", ".1", "A deeper"),
            ("the-first", "x ≡ z × P", ".0", "A deeper"),
            ("two-deep", "Q × Both x z", ".1.two", "Not every"),
        ] {
            let (status, kind, said, _) = of(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}"
            );
            assert!(
                said.starts_with(&format!(
                    "`search`: no proof of `{goal}` was found. {ways} "
                )),
                "{n}: {said}"
            );
            let then = format!(
                ". Searched for by itself, the first part that is left is `{part}`, `x ≡ z`. Congruence closure does not join the two sides"
            );
            assert!(said.contains(&then), "{n}: {said}");
        }
    });
}

/// What was proved without the rule is still proved, and a goal that is no record is refused with no word of parts. (That proofs and steps are kept is held by rounds over real text.)
#[test]
fn it_comes_last() {
    let src = format!(
        "{PRE}
by-the-engine : P × Q
by-the-engine = search (p, q)

by-a-hypothesis : P × Q → P × Q
by-a-hypothesis h = search

no-record : (x z : ℕ) → x ≡ z
no-record x z = search
"
    );
    with(&src, |c| {
        for n in ["by-the-engine", "by-a-hypothesis"] {
            assert_eq!(of(c, n).0, Status::Admitted, "{n}: {}", of(c, n).2);
        }
        let (status, _, said, _) = of(c, "no-record");
        assert_eq!(status, Status::Rejected);
        assert!(!said.contains("for by itself"), "{said}");
    });
}

/// An entry of the list is told as idle if no part made use of it. (Each part's own search would tell of every entry that the other parts needed.) One that fitted the whole goal, and served
/// no part, is idle too. And an entry by which nothing can be rewritten is told only where the call is refused.
#[test]
fn an_entry_is_idle_if_no_part_made_use_of_it() {
    let src = format!(
        "{PRE}
axiom r : ℕ

each-serves-a-part : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × Q
each-serves-a-part x y z e f = search (p, q)

one-serves-none : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × Q
one-serves-none x y z e f = search (p, q, r)

axiom Flat : Type 0
axiom mk : (x z : ℕ) → Flat → P × (x ≡ z)

one-fitted-the-whole : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
one-fitted-the-whole x y z e f = search (p, mk)

axiom wild : (n : ℕ) → n ≡ zero

one-rewrites-nothing : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × Q
one-rewrites-nothing x y z e f = search (p, q, wild)

one-rewrites-nothing-and-it-is-refused : (x y z : ℕ) → x ≡ y → (P × (x ≡ z)) × Q
one-rewrites-nothing-and-it-is-refused x y z e = search (p, q, wild)
"
    );
    with(&src, |c| {
        let (status, _, said, notes) = of(c, "each-serves-a-part");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(notes, Vec::<String>::new());
        let (status, _, said, notes) = of(c, "one-serves-none");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(notes, ["`search` made no use of `r`"]);
        let (status, _, said, notes) = of(c, "one-fitted-the-whole");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(notes, ["`search` made no use of `mk`"]);
        let told = |notes: &[String]| {
            (notes.iter()).any(|note| note.starts_with("`search` does not rewrite by `wild`"))
        };
        let (status, _, said, notes) = of(c, "one-rewrites-nothing");
        assert_eq!(status, Status::Admitted, "{said}");
        assert!(!told(&notes), "{notes:?}");
        let (status, _, _, notes) = of(c, "one-rewrites-nothing-and-it-is-refused");
        assert_eq!(status, Status::Rejected);
        assert!(told(&notes), "{notes:?}");
    });
}

/// The parts have a count of steps together, looked at before each part: no part is begun once it is spent. The refusal is then the whole goal's, and says so, and that not every way was tried.
/// (Here a test's switch makes the count small, so that the first part spends it.)
#[test]
fn no_part_is_begun_once_the_parts_count_is_spent() {
    let src = format!(
        "{PRE}
t : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × (z ≡ x)
t x y z e f = search
"
    );
    antt_terms::with_large_stack(move |_| {
        use crate::session::hooks::COUNTS_OF_SEARCH;
        COUNTS_OF_SEARCH.set([None, Some(1)]);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        COUNTS_OF_SEARCH.set([None; 2]);
        let (status, kind, said, _) = of(&c, "t");
        assert_eq!((status, kind), (Status::Rejected, Some(EK::NoProofFound)));
        assert!(
            said.starts_with(
                "`search`: no proof of `x ≡ z × z ≡ x` was found. Not every way was tried. "
            ),
            "{said}"
        );
        assert!(
            said.contains("Each part of the goal was then searched for by itself. That broke off before `.1`, since the parts may take 1 steps together: write the record or the pair out, with a call of `search` at each part"),
            "{said}"
        );
        // (`.0` was left by hypotheses and lemmas, and its own search has proved it since)
        let left = "Of the goal's own fields, no proof was found of `.1`.";
        assert!(said.contains(left), "{said}");
    });
}

/// What the goal's own search left comes first, and what it proved follows though the count is spent (a test's switch makes it small). A part that a hypothesis or a lemma proves whole is so proved.
#[test]
fn the_parts_that_were_left_come_first() {
    let src = format!(
        "{PRE}
t : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
t x y z e f = search p

u : (x y z : ℕ) → x ≡ y → y ≡ z → P × ((x ≡ z) × P)
u x y z e f = search p

behind : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × (P × Q)
behind x y z e f = search (p, q)

second : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z) × (z ≡ x)
second x y z e f = search p

axiom At : ℕ → Type 0

refused : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × ((z ≡ x) × At x)
refused x y z e f = search

axiom from-a-path : (m n : ℕ) → suc m ≡ suc n → At m × At n

by-a-later-search : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × (At x × At y)
by-a-later-search x y z e f = search (from-a-path x y)

axiom both : (n : ℕ) → P → At n × At (suc n)

whole : (x y z : ℕ) → x ≡ y → y ≡ z → P × ((x ≡ z) × (P × (At x × At (suc x))))
whole x y z e f = search (p, both)

axiom U : Type 0
axiom from-u : U → P

forward : (x y z : ℕ) → x ≡ y → y ≡ z → U → (x ≡ z) × (At x × At (suc x))
forward x y z e f u = search (both x, from-u) depth 1

record Pt : Type 0 where
  px : ℕ
  py : ℕ

abbrev value : (x y z : ℕ) (c : Pt) → x ≡ y → y ≡ z → (x ≡ z) × ((z ≡ x) × Pt)
value x y z c e f = search

keeps : (x y z : ℕ) (c : Pt) (e : x ≡ y) (f : y ≡ z) → (value x y z c e f).1.1 ≡ c
keeps x y z c e f = λ _. c
"
    );
    antt_terms::with_large_stack(move |_| {
        use crate::session::hooks::COUNTS_OF_SEARCH;
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        for name in ["t", "u", "whole", "forward", "by-a-later-search", "keeps"] {
            assert_eq!(of(&c, name).0, Status::Admitted, "{}", of(&c, name).2);
        }
        let said = of(&c, "refused").2;
        assert!(said.contains("Not every way was tried"), "{said}");
        COUNTS_OF_SEARCH.set([None, Some(1)]);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        COUNTS_OF_SEARCH.set([None; 2]);
        assert_eq!([of(&c, "t").0, of(&c, "behind").0], [Status::Admitted; 2]);
        let said = of(&c, "second").2;
        assert!(said.contains("That broke off before `.2`"), "{said}");
