







            "[needs a calm machine] an exact split 200 deep took {elapsed:?} of processor time: uncounted work in the clause compiler or in its check has grown"
            "data N : Type 0 where\n  z : N\n  s : N → N\nP : {long} → Type 0\nP b = N\nt : (b : {long}) ({names}: P b) → N → N\nt b {names}z = z\nt b {names}(s y) = y\n"
            "elaboration steps {} (measured: 224,688)",
            "elaboration steps {} (measured: 93,588)",
            "exact split, 200 deep: {} elaboration + {} kernel steps, {elapsed:?}",
            "kernel steps {} (67,706 when the bound was set)",
            (Some(then), Some(now)) => now.saturating_sub(then),
            _ => started.elapsed(),
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration < 120_000,
            d.steps.elaboration < 300_000,
            d.steps.elaboration, d.steps.kernel
            d.steps.kernel
            d.steps.kernel < 85_000,
            d.steps.phases.0[at]
            d.steps.phases.0[at]
            elapsed.as_secs() < 30,
            format!("({}s {inner}{})", "s (".repeat(j - 1), ")".repeat(j - 1))
            inner.to_string()
            let at = (Phase::ALL.iter().position(|p| *p == Phase::Confirmation)).expect("a phase");
            let at = (Phase::ALL.iter().position(|p| *p == Phase::Confirmation)).expect("a phase");
            let c = check_file(&exact_split(n), antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        "the check of the clauses of an exact split: {small} steps at 64 deep, {large} at 128: more than 4.2 times as many, and the text is four times as long. Is something made again at each level of a nested pattern? See `Collect::pat` and `Collect::con_pat` in the elaborator"
        "{few} steps with 10 such arguments, {many} with 50: see `stated::closed` in the elaborator"
        );
        );
        );
        );
        );
        );
        // (the kernel's figure holds the clause check's own tasks)
        // the counted part, at 125 deep
        // the uncounted part, at 200 deep: about a second
        10 * large <= 42 * small,
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        if j == 0 {
        let (used, started) = (on_cpu(), Instant::now());
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let elapsed = match (used, on_cpu()) {
        let long = format!("({}N)", "N → ".repeat(200));
        let names: String = (0..n).map(|k| format!("h{k} ")).collect();
        let src = exact_split(125);
        let src = exact_split(200);
        let src = format!(
        line.split_whitespace().next()?.parse().ok()?,
        many - few < 40 * 200,
        println!(
        src.push_str(&format!("t {} = z\n", pat(j, "z")));
        }
        } else {
        })
        })
        };
    ))
    );
    );
    // (the 40 more arguments take fewer steps each than the long type has arrows)
    antt_terms::with_large_stack(|_| {
    assert!(
    assert!(
    for j in 0..n {
    let (few, many) = (confirmation(10), confirmation(50));
    let (small, large) = (confirmation(64), confirmation(128));
    let confirmation = |n: usize| {
    let confirmation = |n: usize| {
    let line = std::fs::read_to_string("/proc/thread-self/schedstat").ok()?;
    let mut src = String::from("data N : Type 0 where\n  z : N\n  s : N → N\nabbrev t : N → N\n");
    let pat = |j: usize, inner: &str| {
    Some(Duration::from_nanos(
    src
    src.push_str(&format!("t {} = y\n", pat(n, "y")));
    use antt_elab::elab::Phase;
    use antt_elab::elab::Phase;
    }
    });
    };
    };
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A second test doubles n and asks that the check's
//! compiling it and matches §13's check of its clauses cost. Two bounds: on the steps, and a loose backstop on processor time at
//! Cost guard: a definition by clauses with an EXACT deep split, the n+1 clauses `t z`, `t (s z)`, …, `t (sⁿ y)`: what
//! n = 200 for work the step count does not see.
//! steps grow no faster than the text.
/// Arguments that all name one argument of a long type: the check reads that type once for a clause, and not once for each of them.
/// Clause j writes j constructors, so the family's text grows with the square of n, and the check of its clauses may grow no faster.
/// stands still while the thread waits its turn on a busy machine.
/// The processor time this thread has used, where `/proc` reports it. Unlike the wall clock it
fn an_exact_deep_split_is_compiled_and_checked_at_a_bounded_cost() {
fn exact_split(n: usize) -> String {
fn on_cpu() -> Option<Duration> {
fn the_check_of_an_exact_deep_split_grows_no_faster_than_its_text() {
fn the_check_reads_the_type_of_an_argument_once_for_a_clause() {
use antt_elab::session::{Status, check_file};
use std::time::{Duration, Instant};
}
}
}
}
}
