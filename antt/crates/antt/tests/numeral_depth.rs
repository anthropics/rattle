





            "abbrev f : ℕ → ℕ → ℕ\nf zero k = k\nf (suc n) k = f n 65536\n",
            "abbrev g : ℕ → ℕ\ng n = go n\n  where\n    go : ℕ → ℕ\n    go m = 65536\n",
            "f",
            "g",
            assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
            d.errors.first().map(|e| e.kind.name())
            let checked = check_file_with(&src, CheckOptions::on(stack));
            let d = (checked.decls.iter().find(|d| d.name == name)).expect("the declaration");
            let stack = antt_terms::StackBudget::at_thread_entry(bytes);
        (
        (
        ),
        ),
        .expect("a thread")
        .expect("the check answers")
        .join()
        .spawn(move || {
        .stack_size(bytes)
        assert_eq!(kind.as_deref(), Some("ResourceLimit"), "{name}");
        first_error_on_a_small_stack("abbrev t : ℕ\nt = let g = (65536 +◌) in g zero\n", "t");
        let kind = first_error_on_a_small_stack(decls, name);
        })
    ] {
    assert_eq!(kind.as_deref(), Some("ResourceLimit"));
    for (decls, name) in [
    let bytes = 4 << 20;
    let kind =
    let src = format!("{NAT}{decls}");
    std::thread::Builder::new()
    }
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`crates/antt-terms/src/stack.rs`; docs/elaborator/s4 §4.5 "numerals"). On a stack too small
//! A numeral makes a term 65,536 constructors deep from five characters, so no probed descent
//! for a frame per constructor, each program here must end in an answer, the item's `ResourceLimit`
//! has gone down that far before the elaborator's own walks over the finished term meet it
//! refusal, and not in "has overflowed its stack", which aborts the test process.
/// A recursive call's argument and a `where` function's body are scanned for what they mention by a
/// recursion that holds no store and so cannot probe (`Scan::go`): it walks the chain in a loop.
/// Synthesizing a section shifts the application so far (`termmap`), before anything probed has
/// The kind of `name`'s first error when `NAT` and `decls` are checked on a 4 MiB thread.
/// walked the numeral.
const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n";
fn a_term_pass_over_a_numeral_probes_the_stack() {
fn first_error_on_a_small_stack(decls: &str, name: &'static str) -> Option<String> {
fn the_unifiers_scan_takes_no_stack_for_a_numeral() {
use antt_elab::session::{CheckOptions, check_file_with};
}
}
}
