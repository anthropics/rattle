



















            "(cons true ".repeat(entries),
            ")".repeat(entries)
            "steps (elaboration, kernel) of a, b, c: {long:?} at 20 entries, {short:?} at 10: two functions are compared anew at each level"
            "steps (elaboration, kernel): {long:?} at 16 entries, {short:?} at 8"
            "{}
            "{}nil{}",
            (short.iter().zip(&long)).all(|(s, l)| l.0 < 6 * s.0 && l.1 < 6 * s.1),
            long.0 < 3 * short.0 && long.1 < 3 * short.1,
            TEXT.replace("REST", "nil")
        (it.steps.elaboration, it.steps.kernel)
        (it.steps.elaboration, it.steps.kernel)
        );
        );
        );
        );
        assert!(
        assert!(
        assert_eq!(it.status, Status::Admitted, "{it:?}");
        assert_eq!(it.status, Status::Admitted, "{it:?}");
        let (short, long) = (steps(10, stack), steps(20, stack));
        let (short, long) = (steps(8, stack), steps(16, stack));
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let it = (checked.decls.iter().find(|d| d.name == "under")).expect("declared");
        let it = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
        let list = format!(
        let text = format!(
    ["a", "b", "c"].map(|name| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    let (open, close) = ("(cons true ".repeat(entries), ")".repeat(entries));
    let checked = check_file_with(&text, CheckOptions::on(stack));
    let steps = |entries: usize, stack: antt_terms::StackBudget| {
    let text = TEXT.replace("REST", &format!("{open}nil{close}"));
    })
    });
    });
    };
  cons : Bool → L → L
  l : T
  nil : L
  true false : Bool
  w : T → T
",
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! clause. Conversion must find the pair again in its record, which names both sides and their type by their nodes; else the cost doubles with each entry.
//! Cost guard: a clause that names its recursive call twice, once as a function. That function is a closure `λ x. h x`, made anew at each run of the
/// The same under a dimension, where the evaluator must remember the call too.
/// The steps of the elaborator and of the kernel on `a`, `b` and `c`, at a list of `entries` entries behind the first.
a : Bool
a = step (short (cons true REST) true) (later (short REST)) refl
abbrev carried : L → Bool → Bool → T
abbrev later : (Bool → T) → T
abbrev pick : Bool → T → T → T
abbrev same : T → T → T
abbrev shaped : (Bool → T) → Bool → T
abbrev short : L → Bool → T
abbrev twice : L → T → T
abbrev written : L → Bool → T
b : Bool
b = step (written (cons true REST) true) (later (written REST)) refl
c : Bool
c = step (carried (cons true REST) false true) (later (carried REST true)) refl
carried (cons d Δ) μ ν = pick ν (shaped (carried Δ d) d) (carried Δ d ν)
carried nil μ ν = l
const TEXT: &str = "data Bool : Type 0 where
data L : Type 0 where
data T : Type 0 where
fn a_call_named_twice_under_a_dimension_does_not_double() {
fn steps(entries: usize, stack: antt_terms::StackBudget) -> [(u64, u64); 3] {
fn twenty_entries_cost_at_most_six_times_ten() {
later f = f false
pick false a b = b
pick true a b = a
same (w a) b = b
same l b = b
shaped f d = w (later f)
short (cons d Δ) ν = pick ν (shaped (short Δ) d) (short Δ ν)
short nil ν = l
step : (σ τ : T) → Id T σ (w τ) → Bool
step σ τ e = true
twice (cons d Δ) a = same (twice Δ l) (twice Δ a)
twice nil a = a
under : (y : T) (P : T → Type 0) → (i : 𝕀) → P l → P (twice {list} l)
under y P i h = h
use antt_elab::session::{CheckOptions, Status, check_file_with};
written (cons d Δ) ν = pick ν (shaped (λ x. written Δ x) d) (written Δ ν)
written nil ν = l
}
}
}
