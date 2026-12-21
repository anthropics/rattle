// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Contexts share what they know of how goals are shown (`antt_elab::elab::Display`: which binders are hidden, which are
//! hypotheses that no pattern names). A nest of matches adds to that at each match and every context keeps its own. It lives
//! outside the value store, so no limit sees it. Copied whole at every match it costs the square of the nest's depth: 32,768
//! matches with eight recursive fields each, admitted, took 7.3 GB. So this test reads the process's own peak memory.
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

/// 8,192 such matches. The process peaks at 688 MB, and in proportion at other depths: 366 MB at half, 1,320 MB at twice. Where the peak
/// cannot be read the test says so and checks nothing.
#[test]
fn a_deep_nest_of_matches_with_many_hypotheses_takes_memory_in_proportion() {
    antt_process_sys::no_huge_pages(); // as antt does when it starts: where a machine hands them out, they raise the peak
