












                    "  h{i} : (ℕ → ℕ) → ℕ → ℕ\n  h{i} r zero = plus (h{p} r n) (h{p} r zero)\n  h{i} r (suc k) = plus (h{p} r k) (h{p} r (suc k))\n"
                "{pad}{name} x = elim [ c0 ↦ {next} x c0 | c1 ↦ {next} (suc x) c1 | c2 ↦ {next} x c3 | c3 ↦ x ]\n{pad}  where\n"
                &format!("  h{i} : Id ℕ a b\n  h{i} = trans h{p} (trans refl (trans refl refl))\n");
                );
                let p = i - 1;
                let p = i - 1;
                s += &format!(
                s += &format!("  h{i} : ℕ → ℕ\n  h{i} zero = h{p} x\n  h{i} (suc k) = h{p} k\n");
             abbrev f : (a b : ℕ) → Id ℕ a b → Id ℕ a b\nf a b p = hLAST\n  where\n  h0 : Id ℕ a b\n  h0 = trans p (trans refl refl)\n",
            "abbrev f : ℕ → C → ℕ\nf x = elim [ c0 ↦ hLAST x | c1 ↦ hLAST (suc x) | c2 ↦ h0 x | c3 ↦ x ]\n  where\n  h0 : ℕ → ℕ\n  h0 zero = x\n  h0 (suc k) = k\n",
            "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST (λ j. f n j) y\n  where\n  h0 : (ℕ → ℕ) → ℕ → ℕ\n  h0 r zero = r zero\n  h0 r (suc k) = r k\n",
            "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST y\n  where\n  h0 : ℕ → ℕ\n  h0 k = plus n k\n",
            "abbrev trans : {A : Type 0} {x y z : A} → Id A x y → Id A y z → Id A x z\ntrans refl q = q\n\
            "f".to_string()
            "{f:?}\n{src}"
            );
            .find(|d| d.name == "f")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
            antt_elab::session::Status::Admitted,
            f.status,
            for i in 1..=m {
            for i in 1..=w {
            format!("g{d}")
            let mut s = String::from(
            let mut s = String::from(
            let next = format!("g{}", d + 1);
            let p = i - 1;
            let p = i - 1;
            s
            s
            s +=
            s += &format!(
            s += &format!("  h{i} : ℕ → ℕ\n  h{i} k = plus (h{p} k) (h{p} (suc k))\n");
            s += &format!("{pad}{name} x = elim [ c0 ↦ x | c1 ↦ suc x | c2 ↦ zero | c3 ↦ x ]\n");
            }
            }
        "a chain of functions by clauses: {small} elaboration steps at 128, {large} at 256: more than 2.3 times as many. Is something zonked again for each function lifted before it? See `MetaCxt::zonk_spelled_as_with_aux` in elab/meta.rs"
        "a chain of functions that hand a recursive call on",
        "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST y\n  where\n  h0 : ℕ → ℕ\n  h0 zero = n\n  h0 (suc k) = k\n",
        "the functions of a block beneath a bare elim of four cases",
        "{what}: {small} elaboration steps at {n}, {large} at {}: more than three times as many. Is a `where` block compiled again by the check of a clause, do the two sides of an equation name two copies of a function, or is the kernel asked about a function's body with the earlier ones substituted? See `hand_over` and `kernel_question_term` in the elaborator",
        )
        )
        )
        )
        );
        .replace("LAST", &m.to_string());
        .replace("LAST", &m.to_string());
        .replace("LAST", &m.to_string());
        .replace("LAST", &w.to_string());
        10 * large <= 23 * small,
        12,
        2 * n
        8,
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(
        f.steps.elaboration
        for i in 1..=m {
        for i in 1..=m {
        if d == depth {
        large <= 3 * small,
        let checked = antt_elab::session::check_file_with(&src, opts);
        let f = (checked.decls.iter())
        let mark = if d == 0 { "abbrev " } else { "" };
        let mut s = String::from(
        let mut s = String::from(
        let name = if d == 0 {
        let opts = antt_elab::session::CheckOptions::on(stack);
        let p = i - 1;
        let pad = "  ".repeat(d);
        let src = format!("{PRELUDE}{text}");
        s
        s
        s += &format!("  h{i} : ℕ → ℕ\n  h{i} zero = h{p} n\n  h{i} (suc k) = h{p} k\n");
        s += &format!("{pad}{mark}{name} : ℕ → C → ℕ\n");
        steps_of_f(chain_by_clauses(128)),
        steps_of_f(chain_by_clauses(256)),
        |m| {
        |w| {
        }
        }
        }
        } else {
        } else {
        },
        },
        };
    )
    );
    );
    );
    );
    );
    .replace("LAST", &m.to_string());
    // (the text itself grows with the square of the depth, by its indentation; the steps do not read that)
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    doubles(
    doubles(
    doubles("a chain of abbreviations", 12, |m| {
    doubles("a chain of functions by clauses", 12, chain_by_clauses);
    doubles("a chain of proofs by a polymorphic trans", 12, |m| {
    doubles("a nest of bare elims with where blocks", 5, nest);
    for d in 0..=depth {
    for i in 1..=m {
    let (small, large) = (
    let (small, large) = (steps_of_f(family(n)), steps_of_f(family(2 * n)));
    let mut s = String::from(
    let mut s = String::new();
    s
    s
    }
    }
    })
    });
    });
  c0 c1 c2 c3 : C
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (docs/elaborator/s6-what-the-kernel-is-asked.md, "`where`-bound functions") checks each of its functions
//! Cost guard: a clause's `where` block is elaborated, compiled and lifted once, and the check that every written clause holds
//! long chain, holds them closer.
//! nest of bare `elim [ … ]`s with blocks. Each test doubles a family's size and asks that the steps no more than treble; one, of a
//! once and names that same function on both sides of the clause's equation. Were a block compiled again for every statement, the
//! price would double with each function of a chain and be multiplied by the number of cases and one for each level of a
/// 256,670 at 128 and 889,438 at 256, where it is 61,368 and 122,040 now.
/// `family` at `n` and at `2 n`.
/// `g0 x = elim [ c0 ↦ g1 x c0 | … ] where g1 x = elim [ … ] where …`, `depth` deep, four cases a level.
/// `m` functions of two clauses each, every one calling the one before.
/// A kernel question about such a body is asked of its zonk. That zonk once substituted
/// and threw away, the type and body of every function and case lifted so far, so the steps grew with the square of the block's length:
/// Each function by clauses is spelled by the rule of the declaration's own zonk. That once also zonked,
/// Each function's body leaves to inference an implicit argument whose type is another implicit argument (`{A} {x y z : A}`).
/// the block's earlier functions too, so each was checked again inside every later one: 43,598 steps at 12 and 178,874 at 24,
/// The elaboration steps of `f`, admitted, in `PRELUDE` followed by `text`.
/// where it is 17,882 and 34,706 now.
abbrev plus : ℕ → ℕ → ℕ
const PRELUDE: &str = "\
data C : Type 0 where
data ℕ : Type 0 where
fn a_bare_elim_over_a_block() {
fn a_chain_of_abbreviations_each_used_twice() {
fn a_chain_of_functions_by_clauses() {
fn a_chain_of_functions_that_hand_a_recursive_call_on() {
fn a_chain_of_proofs_with_an_implicit_typed_by_an_implicit() {
fn a_long_chain_of_functions_by_clauses() {
fn a_nest_of_bare_elims_with_blocks() {
fn chain_by_clauses(m: usize) -> String {
fn doubles(what: &str, n: usize, family: impl Fn(usize) -> String) {
fn nest(depth: usize) -> String {
fn steps_of_f(text: String) -> u64 {
plus (suc n) m = suc (plus n m)
plus zero m = m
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
}
