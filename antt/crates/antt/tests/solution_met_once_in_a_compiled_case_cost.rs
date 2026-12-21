// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: an implicit argument left to inference in a deep context, beneath three path constructors' patterns, costs the kernel what the
//! written argument costs. (Made for the compiler of matches that was replaced, which made a compiled case a definition: a solution that is met
//! once and was kept folded there named the whole context in its spine, and dragged dead entries into the telescope of that case and of every later
//! one: docs/elaborator/s5 §5.9. No case is made a definition now; what the guard asserts still says something.)

use antt_elab::session::{Status, check_file};

/// The kernel's steps for `qr3`, admitted, in `src`.
fn kernel_steps(src: &str) -> u64 {
    let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "qr3").expect("qr3");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    d.steps.kernel
}

#[test]
fn a_solution_met_once_costs_the_kernel_what_the_written_argument_costs() {
    antt_terms::with_large_stack(|_| {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../../fixtures/surface/accept/clauses/ASolutionMetOnceIsWrittenOutInACompiledCase.antt",
        );
        let inferred = std::fs::read_to_string(path).expect("the fixture");
        let written = inferred.replace("suc (k2ₓ (qr3", "suc (k2ₓ {A = IS j} (qr3");
        assert_ne!(inferred, written);
