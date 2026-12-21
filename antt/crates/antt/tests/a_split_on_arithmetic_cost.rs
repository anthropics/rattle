// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a case split does not wait on a native operation's call on literals.
//! `f` recurses on a count, which is a literal, and stops as soon as its number, halved at each turn, has run
//! out: after as many turns as the number has binary digits. `id1` is the older definition, so conversion unfolds `f 16384 3` on the
//! right first, and the two sides meet as two copies of one half-finished computation. The inner split once waited
//! on the folded call `3 / 2`, and two such splits were compared by their cases, under fresh variables. There the number is unknown
//! and the early stop cannot fire, while the count still does: 54 kernel steps for each unit of the count's VALUE, 884,903 in all. In
//! `both`, where both cases recurse, the walk doubled with each unit, and a true statement met the step limit at a count of 22.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌/◌

abbrev id1 : ℕ → ℕ
id1 x = x

abbrev f : ℕ → ℕ → ℕ
f zero a = a
f (suc n) zero = 0
f (suc n) (suc a) = f n (suc a / 2)

by-the-digits : Id ℕ (id1 (f 16384 3)) (f 16384 3)
by-the-digits = refl

abbrev g : ℕ → ℕ → ℕ
g zero a = a
g (suc n) zero = g n (1 / 1)
g (suc n) (suc a) = g n (suc a / 2)

both : Id ℕ (id1 (g 22 3)) (g 22 3)
both = refl
";

#[test]
fn two_copies_of_a_recursion_on_a_count_cost_by_the_turns_that_it_takes() {
    antt_terms::with_large_stack(|stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            TEXT,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        // (kernel steps when set; the bound is twice each figure)
        for (name, when_set) in [("by-the-digits", WHEN_SET.0), ("both", WHEN_SET.1)] {
            let d = (checked.decls.iter())
                .find(|d| d.name == name)
                .unwrap_or_else(|| panic!("no declaration {name}"));
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert!(
                d.steps.kernel <= 2 * when_set,
                "`{name}` took {} kernel steps, over twice the {when_set} measured when this bound was set: a case split probably waits again on a native operation's \
                 call on literals, and conversion compares two such splits by their cases",
                d.steps.kernel
            );
        }
    });
}

/// Kernel steps of `by-the-digits` and of `both` when set.
const WHEN_SET: (u64, u64) = (251, 740);

/// The steps of the check of `t`, which must be admitted (the more of elaboration's and the kernel's).
fn cost_of_t(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let options = CheckOptions {
            natives,
            ..CheckOptions::on(stack)
        };
        let checked = check_file_with(&text, options);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{t:?}");
        t.steps.kernel.max(t.steps.elaboration)
    })
}

/// One function under the names `f` and `g`, with `ONE` written in two ways, and then `t`.
fn twins(clauses: &str, t: &str) -> String {
    let twin = |f: &str, one: &str| {
        let clauses = clauses.replace('F', f).replace("ONE", one);
        format!("abbrev {f} : ℕ → ℕ → ℕ\n{clauses}\n\n")
    };
    format!(
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌/◌, ◌^◌, min, compare\nfrom Prim.Native.Nat.Ordering use lt, eq, gt\n\n{}{}{t}\n",
        twin("f", "1"),
        twin("g", "0 + 1")
    )
}

/// A call's argument may itself be a call on literals: 3,539,144 steps before, in elaboration and kernel together.
#[test]
fn a_split_does_not_wait_on_a_call_under_a_call() {
    let halving = "F zero a = a\nF (suc n) zero = 0\nF (suc n) (suc a) = F n ((suc a + 0) / 2)";
    let t = "t : Id ℕ (f 65536 3) (g 65536 3)\nt = refl";
    let steps = cost_of_t(twins(halving, t));
    assert!(steps < 500, "{steps} kernel steps");
}

/// A nest of calls over a variable is gone over once, and not from each level at which a split meets it.
#[test]
fn a_nest_of_calls_over_a_variable_is_gone_over_once() {
    let counting = "F zero a = a\nF (suc n) a = elim (compare a 5) as (λ _. ℕ) [ lt ↦ F n (a + 1) | eq ↦ 0 | gt ↦ ONE ]";
    let steps = |n: u32| {
        let t = format!("t : (x : ℕ) → Id ℕ (f {n} x) (g {n} x)\nt x = refl");
        cost_of_t(twins(counting, &t))
    };
    let (short, long) = (steps(1000), steps(2000));
