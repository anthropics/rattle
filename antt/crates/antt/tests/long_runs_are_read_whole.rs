



             t = λ A x (i : 𝕀). λ [ i = 0 ]. [ {} ]\n",
             t = λ A x y (i : 𝕀). hcom 0 1 A [ i = 0 ↦ j. {first}{} ] x\n",
            " | i = 0 ↦ j. x".repeat((1 << 15) - 1)
            "t : (A : Type 0) (x : A) (i : 𝕀) → [ i = 0 ] → A\n\
            "t : (A : Type 0) (x y : A) (i : 𝕀) → A\n\
            clauses(second)
            Err(e) => e.kind.name(),
            Ok(_) => String::from("admitted"),
        "BoundaryMismatch",
        "the honest twin"
        )
        )
        format!(
        format!(
        let mut s = format!("i = 0 ↦ x | i = 0 ↦ {second}");
        let mut session = antt_elab::session::kernel::core_session(stack);
        match session.load(&src) {
        refused_with(text("x")),
        s
        s.push_str(&" | i = 0 ↦ x".repeat((1 << 15) - 1));
        }
    );
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(refused_with(text("A")), "TypeMismatch");
    assert_eq!(refused_with(text("y")), "BoundaryMismatch");
    assert_ne!(
    assert_ne!(refused_with(text("x")), "TypeMismatch", "the honest twin");
    let clauses = |second: &str| {
    let text = |first: &str| {
    let text = |second: &str| {
    })
    };
    };
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a megabyte each, and not kept as fixtures.
//! A system, or a composition's tubes, can have more parts than fit in sixteen bits. The kernel
//! keeps such parts in one run (`Terms::args`), and a length or an index that wrapped anywhere on
//! length modulo 2¹⁶. Its honest twin is not refused for that part. The texts are made here, at half
//! the way would show it only the first few: what it admitted would not be the term that was
//! written. Each program here is wrong in ONE part, and is well typed if the run is read as its
/// A composition's run is four parts and two for each tube. With 2¹⁵ tubes it wraps to the four: a
/// A system of 2¹⁵ + 1 clauses is a run of 2¹⁶ + 2 parts, which wraps to its first clause. The
/// composition with no tube. The first tube differs from the cap.
/// second clause holds a type where an element is due.
/// The kind of the error with which the core text `src` is refused, or "admitted".
fn refused_with(src: String) -> String {
fn the_first_of_32_768_tubes_is_checked() {
fn the_second_of_32_769_clauses_is_checked() {
}
}
}
