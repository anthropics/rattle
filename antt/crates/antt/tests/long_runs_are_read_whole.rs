// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A system, or a composition's tubes, can have more parts than fit in sixteen bits. The kernel
//! keeps such parts in one run (`Terms::args`), and a length or an index that wrapped anywhere on
//! the way would show it only the first few: what it admitted would not be the term that was
//! written. Each program here is wrong in ONE part, and is well typed if the run is read as its
//! length modulo 2¹⁶. Its honest twin is not refused for that part. The texts are made here, at half
//! a megabyte each, and not kept as fixtures.

/// The kind of the error with which the core text `src` is refused, or "admitted".
fn refused_with(src: String) -> String {
    antt_terms::with_large_stack(move |stack| {
        let mut session = antt_elab::session::kernel::core_session(stack);
        match session.load(&src) {
            Ok(_) => String::from("admitted"),
            Err(e) => e.kind.name(),
        }
    })
}

/// A system of 2¹⁵ + 1 clauses is a run of 2¹⁶ + 2 parts, which wraps to its first clause. The
/// second clause holds a type where an element is due.
#[test]
fn the_second_of_32_769_clauses_is_checked() {
    let clauses = |second: &str| {
        let mut s = format!("i = 0 ↦ x | i = 0 ↦ {second}");
        s.push_str(&" | i = 0 ↦ x".repeat((1 << 15) - 1));
        s
    };
