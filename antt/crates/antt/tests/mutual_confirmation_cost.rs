// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards: what the check of the written clauses (docs/elaborator/s6-what-the-kernel-is-asked.md) costs a `mutual` function block. The members' eliminators
//! are bound outside their arguments, so that two unfoldings of a member share their cases, and the members name one definition for each motive and case.

/// The elaboration and the kernel steps of a block, all of whose `members` are admitted. Each member is reported with its own admission's
/// steps and its auxiliary definitions', and the first with the block's elaboration and every clause's question: so they are summed.
fn steps_of_the_block(checked: &antt_elab::session::Checked, members: &[&str]) -> (u64, u64) {
    members.iter().fold((0, 0), |(e, k), m| {
        let d = (checked.decls.iter())
            .find(|d| d.name == *m)
            .unwrap_or_else(|| panic!("no declaration {m}: {:?}", checked.decls));
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        (e + d.steps.elaboration, k + d.steps.kernel)
    })
}

/// Three sorts of `n` constructors each and a block of three functions over them. `siblings`: each clause calls all three members;
/// else each calls its own member three times.
fn three_sorts(n: usize, siblings: bool) -> String {
    use std::fmt::Write;
    let sorts = [("A", "a"), ("B", "b"), ("C", "c")];
    let mut t = String::from(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\nmutual\n",
    );
    for (s, c) in sorts {
        write!(t, "  data {s} : Type 0 where\n    {c}0 : ℕ → {s}\n").unwrap();
        for k in 1..n {
            match siblings {
                true => writeln!(t, "    {c}{k} : A → B → C → ℕ → {s}").unwrap(),
                false => writeln!(t, "    {c}{k} : {s} → {s} → {s} → ℕ → {s}").unwrap(),
            }
        }
    }
    t.push_str("mutual\n");
    for (s, c) in sorts {
        write!(t, "  size{s} : {s} → ℕ\n  size{s} ({c}0 x0) = suc x0\n").unwrap();
        for k in 1..n {
            let (f, g, h) = match siblings {
                true => ("A", "B", "C"),
                false => (s, s, s),
            };
            writeln!(
                t,
                "  size{s} ({c}{k} x0 x1 x2 x3) = suc (size{f} x0 + size{g} x1 + size{h} x2 + x3)"
            )
            .unwrap();
        }
    }
    t
}

fn checked(text: String) -> antt_elab::session::Checked {
    antt_terms::with_large_stack(move |stack| antt_elab::session::check_file(&text, stack))
}

/// A call of a sibling costs the kernel less than twice what a call of the member itself costs.
#[test]
fn sibling_calls_cost_the_kernel_about_what_a_members_own_calls_cost() {
    let [with, without] = [true, false].map(|siblings| {
        steps_of_the_block(
            &checked(three_sorts(16, siblings)),
            &["sizeA", "sizeB", "sizeC"],
        )
        .1
    });
    assert!(
        with * 10 <= without * 18,
