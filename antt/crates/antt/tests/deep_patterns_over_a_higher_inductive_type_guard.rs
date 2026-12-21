// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the clause compiler notes for sibling uniformity beneath higher inductive matches (`antt_elab`'s `clauses::split`, `SibNote`;
//! matches §11.5) grows with the context and the depth of the match, and is written out by position only where the
//! verdict reads it: where some split took a sibling and, for a leaf, above such a place.
//! Written out at every split and leaf it took the fourth power of the depth in memory, and the verdict over it the fifth in time, and
//! no step counts either, so that no limit saw them.
//! So this test reads the process's own peak memory.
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

/// `u z`, `u (l i)`, `u (s z a0)`, `u (s (l i) a0)`, … down to `u (s (… (s x a0) …) a79)`: every split of the first argument is on a
/// higher inductive type and stands beneath all those above it, and every leaf has its clause's `a`s live. The cases `z` and `l i` go on
/// to match `wr m` and then `d0`, `d1 e`, a split that takes the sibling `m`; all the others leave `w` and `d` variables. The process peaks
/// at 104 MB; at 1,609 MB with every record written out. Where the peak cannot be read the test says so and
/// checks only the verdict.
#[test]
fn patterns_nested_deep_over_a_higher_inductive_type_take_little_memory() {
    const DEPTH: usize = 80;
    let nest = |k: usize, bottom: &str| {
        let fields: String = (0..k).map(|i| format!(" a{i})")).collect();
        format!("{}{bottom}{fields}", "(s ".repeat(k))
