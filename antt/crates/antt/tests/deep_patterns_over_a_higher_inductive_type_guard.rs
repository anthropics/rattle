


            src += &format!("u {} w d = zero\n", nest(k, bottom));
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata D : Type 0 where\n  d0 : D\n  d1 : D → D\n\ndata W : Type 0 where\n  wr : ℕ → W\n\ndata Z : Type 0 where\n  z : Z\n  s : Z → ℕ → Z\n  l : (i : 𝕀) → Z [ i = 0 ↦ z | i = 1 ↦ z ]\n\nabbrev u : Z → W → D → ℕ\n",
        "patterns {DEPTH} deep over a higher inductive type took the process to {peak} bytes, over the ceiling of 400 MiB: are records of sibling uniformity written out that the verdict does not read?"
        "patterns {DEPTH} deep over a higher inductive type: the process peaked at {peak} bytes"
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(u.errors.is_empty(), "{:?}", u.errors);
        for bottom in ["z", "(l i)"] {
        format!("{}{bottom}{fields}", "(s ".repeat(k))
        let checked = antt_elab::session::check_file_with(&src, opts);
        let fields: String = (0..k).map(|i| format!(" a{i})")).collect();
        let opts = antt_elab::session::CheckOptions::on(stack);
        let u = checked.decls.iter().find(|d| d.name == "u").expect("u");
        peak < 400 << 20,
        println!("no /proc/self/status here: nothing measured");
        return;
        src += &format!("u {bottom} (wr m) d0 = zero\nu {bottom} (wr m) (d1 e) = zero\n");
        }
    );
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    const DEPTH: usize = 80;
    for bottom in ["z", "(l i)"] {
    for k in 1..DEPTH {
    let kib: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    let mut src = String::from(
    let nest = |k: usize, bottom: &str| {
    let Some(peak) = peak_memory() else {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    println!(
    Some(kib * 1024)
    src += &format!("u {} w d = zero\n", nest(DEPTH, "x"));
    }
    }
    });
    };
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Its own test binary with ONE test, so that nothing else moves that peak.
//! matches §11.5) grows with the context and the depth of the match, and is written out by position only where the
//! no step counts either, so that no limit saw them.
//! So this test reads the process's own peak memory.
//! verdict reads it: where some split took a sibling and, for a leaf, above such a place.
//! What the clause compiler notes for sibling uniformity beneath higher inductive matches (`antt_elab`'s `clauses::split`, `SibNote`;
//! Written out at every split and leaf it took the fourth power of the depth in memory, and the verdict over it the fifth in time, and
/// `u z`, `u (l i)`, `u (s z a0)`, `u (s (l i) a0)`, … down to `u (s (… (s x a0) …) a79)`: every split of the first argument is on a
/// at 104 MB; at 1,609 MB with every record written out. Where the peak cannot be read the test says so and
/// checks only the verdict.
/// higher inductive type and stands beneath all those above it, and every leaf has its clause's `a`s live. The cases `z` and `l i` go on
/// The most memory the process has held so far, in bytes (`VmHWM` in `/proc/self/status`); `None`
/// to match `wr m` and then `d0`, `d1 e`, a split that takes the sibling `m`; all the others leave `w` and `d` variables. The process peaks
/// where there is no such file.
fn patterns_nested_deep_over_a_higher_inductive_type_take_little_memory() {
fn peak_memory() -> Option<u64> {
}
}
