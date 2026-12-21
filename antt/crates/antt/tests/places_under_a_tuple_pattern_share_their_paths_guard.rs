// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places under a tuple pattern share their paths (`antt_matches::state`). A pattern `(_ , (_ , (_ , …)))` has a place at every
//! depth, each a step longer than the one above it. As vectors they took the square of the depth, before the clause compiler had
//! looked at a type or taken a step, so that no limit saw it: 32,000 deep took 13 GB. So this test reads the process's own peak memory.
//!
//! Its own test binary with ONE test, so that nothing else moves that peak.

/// The most memory the process has held so far, in bytes (`VmHWM` in `/proc/self/status`); `None`
/// where there is no such file.
fn peak_memory() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    let kib: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kib * 1024)
}

/// 16,000 deep, at an argument of type ℕ, so that the clause compiler's first look at the type ends it with an ordinary error. The
/// process peaks at 69 MB (the `antt` command); with vectors for paths at 3.3 GB. Where the peak cannot be read the test
/// says so and checks nothing.
#[test]
fn a_deep_tuple_pattern_takes_memory_in_proportion() {
    const DEPTH: usize = 16_000;
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev deep : ℕ → ℕ\ndeep {}_{} = zero\n",
