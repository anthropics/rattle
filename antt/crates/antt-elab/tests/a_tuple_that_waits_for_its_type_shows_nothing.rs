






            .expect("the text declares it");
            .find(|d| d.name == "f")
        "\
        "{a_tuple} steps with the tuple, {a_variable} with a variable"
        .collect();
        .map(|k| format!("  let x{k} = dup x{} in\n", k - 1))
        a_tuple < a_variable + (1 << 13),
        assert_eq!(f.status, Status::Admitted, "{:?}", f.errors);
        doublings.concat()
        f.steps.elaboration
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let f = (checked.decls.iter())
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    let a_tuple = steps_with("", "(a , a)");
    let a_variable = steps_with("  let pair : ℕ × ℕ = (a , a) in\n", "pair");
    let doublings: Vec<String> = (1..=12)
    let text = format!(
    })
  suc : ℕ → ℕ
  zero : ℕ
",
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A tuple whose type is not yet determined is put off until the rest of the call is read, and tried again. The refusal
//! of such a try shows no type, so none is read in order to be shown.
/// `?A x₁₂` in order to show it is to walk `x₁₂` written out, a tree of 2¹³ − 1 nodes, at each try. So what the tuple costs more than the variable
/// against `?A x₁₂`, which only the last argument determines, and `x₁₂`, written out, is a tree of 2¹² leaves.
/// is held under that number. Measured when set: 5,298 steps with the tuple and 2,200 with a variable; with the reading put back, 46,259.
/// The elaboration steps of `f`, which is admitted. Under twelve doublings it calls `memd x₁₂ ARGUMENT (λ z (p : ℕ × ℕ). zero)`. The argument is checked
/// The tuple costs little more than a variable of its type in its place. A variable's check is not put off, so no try of it is refused. To read
abbrev dup : {{A : Type 0}} → A → A × A
abbrev memd : {{Y : Type 0}} {{A : Y → Type 0}} (y : Y) → A y → ((z : Y) → A z → ℕ) → ℕ
data ℕ : Type 0 where
dup x = (x , x)
f : ℕ → ℕ
f a =
fn a_tuple_that_waits_for_its_type_has_no_type_read_to_be_shown() {
fn steps_with(before: &str, argument: &str) -> u64 {
memd y x s = zero
use antt_elab::session::{CheckOptions, Status, check_file_with};
{before}  let x0 = a in
{}  memd x12 {argument} (λ z (p : ℕ × ℕ). zero)
}
}
