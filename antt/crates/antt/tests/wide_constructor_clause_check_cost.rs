// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a clause that binds the many fields of one constructor takes room in proportion to their number.

use antt_elab::session::{Status, check_file};

/// The peak of values of `p`, whose clause begins with `left` and binds the fields of `mk`, no more than doubles, and a half (tables grow by leaps), from 2,000 fields to 4,000.
fn takes_room_in_proportion(data: &'static str, left: &'static str) {
    let [small, large] = [2_000, 4_000].map(|n| {
        let names = (0..n).map(|i| format!(" x{i}")).collect::<String>();
        let data = data.replace("FIELDS", &"ℕ → ".repeat(n));
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{data}{left} (mk{names}) = x{}\n",
            n - 1
        );
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&src, stack);
            let d = c.decls.iter().find(|d| d.name == "p").expect("p");
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            d.memory.elaboration_peak_bytes
        })
    });
    assert!(
        2 * large <= 5 * small,
        "{small} bytes at 2,000 fields, {large} at 4,000"
    );
