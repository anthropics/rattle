






            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{data}{left} (mk{names}) = x{}\n",
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            d.memory.elaboration_peak_bytes
            let c = check_file(&src, stack);
            let d = c.decls.iter().find(|d| d.name == "p").expect("p");
            n - 1
        "abbrev p : (a b : ℕ) → Id ℕ a b → (k : ℕ) → P k → ℕ\np a b refl k",
        "abbrev p : P → ℕ\np",
        "data P : Type 0 where\n  mk : FIELDSP\n\n",
        "{small} bytes at 2,000 fields, {large} at 4,000"
        );
        2 * large <= 5 * small,
        antt_terms::with_large_stack(move |stack| {
        INDEXED,
        let data = data.replace("FIELDS", &"ℕ → ".repeat(n));
        let names = (0..n).map(|i| format!(" x{i}")).collect::<String>();
        let src = format!(
        })
    );
    );
    );
    assert!(
    let [small, large] = [2_000, 4_000].map(|n| {
    takes_room_in_proportion(
    takes_room_in_proportion(
    takes_room_in_proportion(INDEXED, "abbrev p : (k : ℕ) → P k → ℕ\np k");
    });
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard: a clause that binds the many fields of one constructor takes room in proportion to their number.
/// A `refl` pattern solves a variable before the fields are bound.
/// Reading the pattern solves one variable (`k := suc n`).
/// The peak of values of `p`, whose clause begins with `left` and binds the fields of `mk`, no more than doubles, and a half (tables grow by leaps), from 2,000 fields to 4,000.
const INDEXED: &str = "data P : ℕ → Type 0 where\n  mk : {n : ℕ} → FIELDSP (suc n)\n\n";
fn after_a_solution() {
fn at_a_plain_type() {
fn at_an_indexed_family() {
fn takes_room_in_proportion(data: &'static str, left: &'static str) {
use antt_elab::session::{Status, check_file};
}
}
}
}
