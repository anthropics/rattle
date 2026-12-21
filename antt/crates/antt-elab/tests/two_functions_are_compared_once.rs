














            ")".repeat(places)
            "{}abbrev row : R → F\nrow T = {row}at zero{}\n\nt : (i : 𝕀) (P : F → Type 0) → P (row T1) → P (row T2)\nt i P p = p\n",
            .collect();
            .map(|k| format!("and (ex (λ x. and (own T x) (at {}))) (", number(k)))
            HEAD.replace("SHOWN", shown),
        (t.status, t.steps.kernel)
        );
        let checked = check_file(&text, stack);
        let number = |n| format!("({}zero{})", "suc (".repeat(n), ")".repeat(n));
        let row: String = (0..places)
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let text = format!(
    antt_terms::with_large_stack(move |stack| {
    assert!(nine.1 < 3 * one.1, "{one:?} at one place, {nine:?} at nine");
    assert_eq!((one.0, nine.0), (Status::Admitted, Status::Admitted));
    assert_eq!(checked(3, "at (suc k)").0, Status::Rejected);
    let (one, nine) = (checked(1, "at k"), checked(9, "at k"));
    })
  abbrev c : F
  abbrev layer : F → F → F → F → F
  abbrev own : Big → F
  and : F → F → F
  at : ℕ → F
  b0 b1 b2 b3 : Big → Big → Big
  c = T.shown (suc zero)
  ex : (Big → F) → F
  hidden : ℕ
  layer a b c d = and (and (T.shown zero) a) (and (and (T.shown zero) b) (and (and (T.shown zero) c) (and (T.shown zero) d)))
  leaf : ℕ → Big
  own (b0 x y) = layer (own x) (own y) c c
  own (b1 x y) = layer c (own x) (own y) c
  own (b2 x y) = layer c c (own x) (own y)
  own (b3 x y) = layer (own y) c c (own x)
  own (leaf x) = T.shown x
  shown : ℕ → F
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A call with more arguments than its body has λs goes through the call that the λs take.
//! compared. The same two functions are met again at each place of a row, each time on another variable, and under a dimension.
//! The shape of a proof. `own T1 x` and `own T2 x` differ in a field that `own` never reads, so their cases are
/// The verdict on a row of `places` places at `T1` against the row at `T2`, and the kernel's steps.
/// With the eliminator made anew at each place, each place costs what the first does.
abbrev T1 : R
abbrev T2 : R
const HEAD: &str = "\
data Big : Type 0 where
data F : Type 0 where
data ℕ : Type 0 where
fn a_further_place_costs_little() {
fn checked(places: usize, shown: &'static str) -> (Status, u64) {
fn functions_that_differ_are_told_apart() {
mod _ (T : R) where
record R : Type 0 where
T1 = record { shown = λ k. at k; hidden = zero }
T2 = record { shown = λ k. SHOWN; hidden = suc zero }
use antt_elab::session::{Status, check_file};
}
}
}
