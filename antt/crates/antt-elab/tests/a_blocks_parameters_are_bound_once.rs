





            .expect("the text declares it");
            .find(|d| d.name == "g")
        "\
        .collect();
        .map(|i| format!("(a{i} : F zero)"))
        assert_eq!(g.status, Status::Admitted);
        g.steps.elaboration
        header.join(" ")
        let checked = check_file(&text, stack);
        let g = (checked.decls.iter())
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(a_parameter < 25, "{a_parameter} steps for each parameter");
    let a_parameter = (steps_under(200) - steps_under(100)) / 100;
    let header: Vec<String> = (0..parameters)
    let text = format!(
    })
  g : ℕ
  g = zero
  suc : ℕ → ℕ
  zero : ℕ
",
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A declaration in a `mod _` block is elaborated under the block's parameters, which are bound as the first entries of its
//! context, once.
/// A parameter's type is read once for the declaration, in some sixteen steps: a second reading shows.
/// The elaboration steps of `g`, which mentions none of the `parameters` of the block that it stands in.
data ℕ : Type 0 where
F : ℕ → Type 0
F n = ℕ
fn a_parameter_whose_type_has_no_blank_is_bound_once() {
fn steps_under(parameters: usize) -> u64 {
mod _ {} where
use antt_elab::session::{Status, check_file};
}
}
