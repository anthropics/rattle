// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a definition by clauses with an EXACT deep split, the n+1 clauses `t z`, `t (s z)`, …, `t (sⁿ y)`: what
//! compiling it and matches §13's check of its clauses cost. Two bounds: on the steps, and a loose backstop on processor time at
//! n = 200 for work the step count does not see.
//! A second test doubles n and asks that the check's
//! steps grow no faster than the text.

use std::time::{Duration, Instant};

use antt_elab::session::{Status, check_file};

/// The processor time this thread has used, where `/proc` reports it. Unlike the wall clock it
/// stands still while the thread waits its turn on a busy machine.
fn on_cpu() -> Option<Duration> {
    let line = std::fs::read_to_string("/proc/thread-self/schedstat").ok()?;
    Some(Duration::from_nanos(
        line.split_whitespace().next()?.parse().ok()?,
    ))
}

fn exact_split(n: usize) -> String {
    let pat = |j: usize, inner: &str| {
        if j == 0 {
            inner.to_string()
        } else {
            format!("({}s {inner}{})", "s (".repeat(j - 1), ")".repeat(j - 1))
        }
    };
    let mut src = String::from("data N : Type 0 where\n  z : N\n  s : N → N\nabbrev t : N → N\n");
    for j in 0..n {
        src.push_str(&format!("t {} = z\n", pat(j, "z")));
    }
    src.push_str(&format!("t {} = y\n", pat(n, "y")));
    src
}

#[test]
fn an_exact_deep_split_is_compiled_and_checked_at_a_bounded_cost() {
    antt_terms::with_large_stack(|_| {
        // the counted part, at 125 deep
        let src = exact_split(125);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(
            d.steps.elaboration < 120_000,
            "elaboration steps {} (measured: 93,588)",
            d.steps.elaboration
        );
        // (the kernel's figure holds the clause check's own tasks)
        assert!(
            d.steps.kernel < 85_000,
            "kernel steps {} (67,706 when the bound was set)",
            d.steps.kernel
        );
        // the uncounted part, at 200 deep: about a second
        let src = exact_split(200);
        let (used, started) = (on_cpu(), Instant::now());
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let elapsed = match (used, on_cpu()) {
            (Some(then), Some(now)) => now.saturating_sub(then),
            _ => started.elapsed(),
