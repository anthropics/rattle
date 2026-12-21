


            .decls
            .expect("deep");
            .find(|d| d.name == "deep")
            .iter()
        "(_ , ".repeat(DEPTH),
        ")".repeat(DEPTH)
        "a tuple pattern {DEPTH} deep took the process to {peak} bytes, over the ceiling of 400 MiB: is a path copied whole at every level?"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev deep : ℕ → ℕ\ndeep {}_{} = zero\n",
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(kinds, ["ExpectedRecord"], "{:?}", deep.errors);
        let checked = antt_elab::session::check_file_with(&src, opts);
        let deep = checked
        let kinds: Vec<String> = deep.errors.iter().map(|e| e.kind.name()).collect();
        let opts = antt_elab::session::CheckOptions::on(stack);
        peak < 400 << 20,
        println!("no /proc/self/status here: nothing measured");
        return;
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    const DEPTH: usize = 16_000;
    let kib: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    let Some(peak) = peak_memory() else {
    let src = format!(
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    println!("a tuple pattern {DEPTH} deep: the process peaked at {peak} bytes");
    Some(kib * 1024)
    });
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! depth, each a step longer than the one above it. As vectors they took the square of the depth, before the clause compiler had
//! Its own test binary with ONE test, so that nothing else moves that peak.
//! looked at a type or taken a step, so that no limit saw it: 32,000 deep took 13 GB. So this test reads the process's own peak memory.
//! The places under a tuple pattern share their paths (`antt_matches::state`). A pattern `(_ , (_ , (_ , …)))` has a place at every
/// 16,000 deep, at an argument of type ℕ, so that the clause compiler's first look at the type ends it with an ordinary error. The
/// process peaks at 69 MB (the `antt` command); with vectors for paths at 3.3 GB. Where the peak cannot be read the test
/// says so and checks nothing.
/// The most memory the process has held so far, in bytes (`VmHWM` in `/proc/self/status`); `None`
/// where there is no such file.
fn a_deep_tuple_pattern_takes_memory_in_proportion() {
fn peak_memory() -> Option<u64> {
}
}
