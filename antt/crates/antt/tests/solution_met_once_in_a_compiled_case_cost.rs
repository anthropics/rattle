




                    "(il k) z) (let q : IS (w j) = il k in q))\n  where\n    w : ℕ → ℕ\n    w x = {w}\n"
                "(il k) z) (let q : IS j = il k in q))\n",
                &format!(
                ),
            "../../fixtures/surface/accept/clauses/ASolutionMetOnceIsWrittenOutInACompiledCase.antt",
            "the kernel's steps with the argument left out, {inferred}, and written, {written}"
            )
            helped(&inferred),
            helped(&written).replace("{A = IS j}", "{A = IS (w j)}"),
            inferred <= written + written / 50,
            s.replace(
        );
        );
        );
        // (Measured when set: 424,362 against 422,270, file totals. The inferred solution is spelled otherwise than the written one.)
        // measured when set: 420,045 both. Before: refused at the limit of 10 M steps, and 107 M at a raised one
        // The same with a larger solution, `IS (w j)`, where `w` is a `where`-bound function whose body is 40 `suc`s. Guards against a refusal.
        assert!(
        assert!(inferred.contains("w x = suc") && written.contains("{A = IS (w j)}"));
        assert_eq!(kernel_steps(&inferred), kernel_steps(&written));
        assert_ne!(inferred, written);
        let (inferred, written) = (
        let (inferred, written) = (kernel_steps(&inferred), kernel_steps(&written));
        let helped = |s: &str| {
        let inferred = std::fs::read_to_string(path).expect("the fixture");
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        let w = format!("{}x{}", "suc (".repeat(40), ")".repeat(40));
        let written = inferred.replace("suc (k2ₓ (qr3", "suc (k2ₓ {A = IS j} (qr3");
        };
    antt_terms::with_large_stack(|_| {
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    d.steps.kernel
    let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "qr3").expect("qr3");
    })
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard: an implicit argument left to inference in a deep context, beneath three path constructors' patterns, costs the kernel what the
//! once and was kept folded there named the whole context in its spine, and dragged dead entries into the telescope of that case and of every later
//! one: docs/elaborator/s5 §5.9. No case is made a definition now; what the guard asserts still says something.)
//! written argument costs. (Made for the compiler of matches that was replaced, which made a compiled case a definition: a solution that is met
/// The kernel's steps for `qr3`, admitted, in `src`.
fn a_solution_met_once_costs_the_kernel_what_the_written_argument_costs() {
fn kernel_steps(src: &str) -> u64 {
use antt_elab::session::{Status, check_file};
}
}
