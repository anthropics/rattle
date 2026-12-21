// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a clause's `where` block is elaborated, compiled and lifted once, and the check that every written clause holds
//! (docs/elaborator/s6-what-the-kernel-is-asked.md, "`where`-bound functions") checks each of its functions
//! once and names that same function on both sides of the clause's equation. Were a block compiled again for every statement, the
//! price would double with each function of a chain and be multiplied by the number of cases and one for each level of a
//! nest of bare `elim [ … ]`s with blocks. Each test doubles a family's size and asks that the steps no more than treble; one, of a
//! long chain, holds them closer.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data C : Type 0 where
  c0 c1 c2 c3 : C
abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)
";

/// The elaboration steps of `f`, admitted, in `PRELUDE` followed by `text`.
fn steps_of_f(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let src = format!("{PRELUDE}{text}");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_file_with(&src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let f = (checked.decls.iter())
            .find(|d| d.name == "f")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
        assert_eq!(
            f.status,
            antt_elab::session::Status::Admitted,
            "{f:?}\n{src}"
        );
        f.steps.elaboration
    })
}

/// `family` at `n` and at `2 n`.
fn doubles(what: &str, n: usize, family: impl Fn(usize) -> String) {
    let (small, large) = (steps_of_f(family(n)), steps_of_f(family(2 * n)));
    assert!(
        large <= 3 * small,
        "{what}: {small} elaboration steps at {n}, {large} at {}: more than three times as many. Is a `where` block compiled again by the check of a clause, do the two sides of an equation name two copies of a function, or is the kernel asked about a function's body with the earlier ones substituted? See `hand_over` and `kernel_question_term` in the elaborator",
        2 * n
    );
}

#[test]
fn a_chain_of_abbreviations_each_used_twice() {
    doubles("a chain of abbreviations", 12, |m| {
        let mut s = String::from(
            "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST y\n  where\n  h0 : ℕ → ℕ\n  h0 k = plus n k\n",
        )
        .replace("LAST", &m.to_string());
        for i in 1..=m {
            let p = i - 1;
            s += &format!("  h{i} : ℕ → ℕ\n  h{i} k = plus (h{p} k) (h{p} (suc k))\n");
        }
        s
    });
}

/// Each function's body leaves to inference an implicit argument whose type is another implicit argument (`{A} {x y z : A}`).
/// A kernel question about such a body is asked of its zonk. That zonk once substituted
/// the block's earlier functions too, so each was checked again inside every later one: 43,598 steps at 12 and 178,874 at 24,
/// where it is 17,882 and 34,706 now.
#[test]
fn a_chain_of_proofs_with_an_implicit_typed_by_an_implicit() {
    doubles("a chain of proofs by a polymorphic trans", 12, |m| {
        let mut s = String::from(
            "abbrev trans : {A : Type 0} {x y z : A} → Id A x y → Id A y z → Id A x z\ntrans refl q = q\n\
             abbrev f : (a b : ℕ) → Id ℕ a b → Id ℕ a b\nf a b p = hLAST\n  where\n  h0 : Id ℕ a b\n  h0 = trans p (trans refl refl)\n",
        )
        .replace("LAST", &m.to_string());
        for i in 1..=m {
            let p = i - 1;
            s +=
                &format!("  h{i} : Id ℕ a b\n  h{i} = trans h{p} (trans refl (trans refl refl))\n");
        }
        s
    });
}

/// `m` functions of two clauses each, every one calling the one before.
fn chain_by_clauses(m: usize) -> String {
    let mut s = String::from(
        "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST y\n  where\n  h0 : ℕ → ℕ\n  h0 zero = n\n  h0 (suc k) = k\n",
    )
    .replace("LAST", &m.to_string());
    for i in 1..=m {
        let p = i - 1;
