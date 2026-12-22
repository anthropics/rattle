







                "  size{s} ({c}{k} x0 x1 x2 x3) = suc (size{f} x0 + size{g} x1 + size{h} x2 + x3)"
                false => (s, s, s),
                false => writeln!(t, "    {c}{k} : {s} → {s} → {s} → ℕ → {s}").unwrap(),
                t,
                true => ("A", "B", "C"),
                true => writeln!(t, "    {c}{k} : A → B → C → ℕ → {s}").unwrap(),
            "abbrev lem_{c} : (x0 : A) (x1 : B) (x2 : C) (x3 : ℕ) → {a} → {b} → {of_c} → {goal}\nlem_{c} x0 x1 x2 x3 h0 h1 h2 = rfl'\n"
            "abbrev unf_{c} : (x0 : A) (x1 : B) (x2 : C) (x3 : ℕ) → Eq' (size{s} ({c} x0 x1 x2 x3)) ({sum})\nunf_{c} x0 x1 x2 x3 = rfl'\n"
            &["sizeA", "sizeB", "sizeC"],
            &["unf_a1", "unf_b2", "unf_c3"],
            &checked(three_sorts(16, siblings)),
            &checked(with_lemmas(n, lemma)),
            )
            .find(|d| d.name == *m)
            .unwrap();
            .unwrap_or_else(|| panic!("no declaration {m}: {:?}", checked.decls));
            format!("  ok{s} : (t : {s}) → {}\n  ok{s} ({c}0 x0) = rfl'\n{}", same(s, "t"), (1..n).map(clause).collect::<String>())
            let (f, g, h) = match siblings {
            let clause = |k| format!("  ok{s} ({c}{k} x0 x1 x2 x3) = lem_{c}{k} x0 x1 x2 x3 (okA x0) (okB x1) (okC x2)\n");
            match siblings {
            same("A", "x0"),
            same("B", "x1"),
            same("C", "x2"),
            same(s, &format!("({c} x0 x1 x2 x3)")),
            writeln!(
            }
            };
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\nmutual\n",
        "{small:?} steps at 8 constructors a sort, {large:?} at 32"
        "{small} steps at 16 constructors a sort, {large} at 32"
        "{with} kernel steps with sibling calls, {without} without: over 1.8 times"
        (e + d.steps.elaboration, k + d.steps.kernel)
        )
        )
        )
        )
        );
        .1
        .collect();
        .flat_map(|it| (1..n).map(move |k| (it, k)));
        .into_iter()
        .map(|((s, c), k)| lemma(s, format!("{c}{k}"), sum))
        .replace("\n◌+◌ :", "\nabbrev ◌+◌ :");
        .replace("mutual\n  sizeA", "abbrev mutual\n  sizeA")
        2 * large <= 5 * small,
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        e + k
        for k in 1..n {
        for k in 1..n {
        format!(
        format!(
        large.0 <= 2 * small.0 && large.1 <= 3 * small.1,
        let (a, b, of_c, goal) = (
        let (e, k) = steps_of_the_block(&checked(format!("{}abbrev mutual\n{block}", with_lemmas(n, lemma))), &["okA", "okB", "okC"]);
        let block: String = [("A", "a"), ("B", "b"), ("C", "c")].map(member).concat();
        let d = (checked.decls.iter())
        let member = |(s, c): (&str, &str)| {
        steps_of_the_block(
        steps_of_the_block(
        with * 10 <= without * 18,
        write!(t, "  data {s} : Type 0 where\n    {c}0 : ℕ → {s}\n").unwrap();
        write!(t, "  size{s} : {s} → ℕ\n  size{s} ({c}0 x0) = suc x0\n").unwrap();
        }
        }
        };
    );
    );
    );
    );
    antt_terms::with_large_stack(move |stack| antt_elab::session::check_file(&text, stack))
    assert!(
    assert!(
    assert!(
    for (s, c) in sorts {
    for (s, c) in sorts {
    format!("{text}data Eq' (a : ℕ) : ℕ → Type 0 where\n  rfl' : Eq' a a\n{lemmas}")
    let [small, large] = [16, 32].map(|n| {
    let [small, large] = [8, 32].map(|n| {
    let [with, without] = [true, false].map(|siblings| {
    let each = [("A", "a"), ("B", "b"), ("C", "c")]
    let lemma = |s: &str, c: String, _: &str| {
    let lemma = |s: &str, c: String, sum: &str| {
    let lemmas: String = each
    let mut t = String::from(
    let same = |s: &str, x: &str| format!("Eq' (size{s} {x}) (size{s} {x})");
    let sorts = [("A", "a"), ("B", "b"), ("C", "c")];
    let sum = "suc (sizeA x0 + sizeB x1 + sizeC x2 + x3)";
    let text = three_sorts(n, true)
    members.iter().fold((0, 0), |(e, k), m| {
    t
    t.push_str("mutual\n");
    use std::fmt::Write;
    }
    }
    })
    });
    });
    });
    };
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! are bound outside their arguments, so that two unfoldings of a member share their cases, and the members name one definition for each motive and case.
//! Cost guards: what the check of the written clauses (docs/elaborator/s6-what-the-kernel-is-asked.md) costs a `mutual` function block. The members' eliminators
/// A block of proofs about the block, each clause of which calls all three members (fixture MutualProofBlockSiblingCalls), grows with its clauses.
/// A call of a sibling costs the kernel less than twice what a call of the member itself costs.
/// A lemma that holds by `rfl'`, after ι on one side and an unfolding for each recursive call on the other, meets the cases by identity: it pays
/// else each calls its own member three times.
/// no more than a step or so for each (fixture MutualUnfoldingsShareTheirCases).
/// steps and its auxiliary definitions', and the first with the block's elaboration and every clause's question: so they are summed.
/// The block, with `abbrev`, and for each constructor a lemma: `lemma` of the sort, the constructor and the sum of the recursive calls.
/// The elaboration and the kernel steps of a block, all of whose `members` are admitted. Each member is reported with its own admission's
/// Three sorts of `n` constructors each and a block of three functions over them. `siblings`: each clause calls all three members;
fn a_mutual_proof_block_with_sibling_calls_grows_with_its_clauses() {
fn checked(text: String) -> antt_elab::session::Checked {
fn sibling_calls_cost_the_kernel_about_what_a_members_own_calls_cost() {
fn steps_of_the_block(checked: &antt_elab::session::Checked, members: &[&str]) -> (u64, u64) {
fn three_sorts(n: usize, siblings: bool) -> String {
fn two_unfoldings_of_a_mutual_function_share_their_cases() {
fn with_lemmas(n: usize, lemma: impl Fn(&str, String, &str) -> String) -> String {
}
}
}
}
}
}
}
