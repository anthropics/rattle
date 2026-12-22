









        "b"
        &judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        assert!(words.contains("a scope of 2 binder(s)"), "{depth}: {words}");
        call,
        let words = refusal(|g| at(g, depth));
        name(&judged(Globals::on(antt_terms::StackBudget::UNLIMITED)), 1),
        return String::from("(it was not refused)");
        |g: &Globals, depth| in_a_scope_of_two(g, |p, s, ts| p.term_in_at(s, depth, var(ts, 0)));
    )
    );
    ask(&printer, &scope, ts)
    assert!(!names.contains("y"));
    assert!(names.contains("y"));
    assert!(past.contains("index out of bounds"), "{past}");
    assert!(refusal(|g| name(g, usize::MAX)).contains("index out of bounds"));
    assert_eq!(
    assert_eq!((at(&g, 2), at(&g, 1)), ("b".to_string(), "a".to_string()));
    assert_eq!((names.contains("x"), names.count_of("x")), (false, 0));
    for depth in [3, usize::MAX] {
    let at =
    let Err(panic) = catch_unwind(AssertUnwindSafe(|| call(g))) else {
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut names = Names::default();
    let name = |g: &Globals, lvl| in_a_scope_of_two(g, |_, scope, _| scope.name(lvl).to_string());
    let names = [Some(ts.name("a")), Some(ts.name("b"))];
    let past = refusal(|g| name(g, 2));
    let printer = Printer::new(ts, g.items(), antt_terms::StackBudget::UNLIMITED);
    let scope = printer.scope(&names, &[], &[], &[Arc::from("reserved")], &[]);
    let ts = g.terms();
    let words = panic.downcast_ref::<String>().cloned();
    names.reserve_quiet("y");
    names.unreserve_quiet("x");
    names.unreserve_quiet("y");
    refusal_in(
    ts.add(Tm::Var(Ix(i)))
    words.unwrap_or_else(|| (*panic.downcast_ref::<&str>().expect("a message")).into())
    }
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each is held here beside an honest call.
//! numbers must not wrap, or the function would go on with another place.
//! Some public functions take a place, a depth or a level as a plain number. Arithmetic on those
/// `usize::MAX` wrapped to the place before the scope's first, which is the reserved name's.
/// A term is printed over the first `depth` binders of a scope. One binder too many was printed by
/// Giving back a name that was never taken left its count at 2³² − 1, and the name read as taken.
/// the whole scope, and `usize::MAX` by none of it: the bound `Var(0)` came out as `#0`.
/// The words with which `call` is refused in the session `g`.
/// What `ask` says of the scope `[a, b]`, below which one name is reserved.
fn a_name_that_was_never_taken_is_not_taken_when_given_back() {
fn a_scope_has_no_name_past_its_last() {
fn a_term_is_not_printed_deeper_than_its_scope() {
fn in_a_scope_of_two<T>(g: &Globals, ask: impl FnOnce(&Printer<'_>, &Scope, &Terms) -> T) -> T {
fn refusal<T>(call: impl FnOnce(&Globals) -> T) -> String {
fn refusal_in<T>(g: &Globals, call: impl FnOnce(&Globals) -> T) -> String {
fn var(ts: &Terms, i: u32) -> TmId {
use antt_terms::Globals;
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use antt_text::print;
use crate::judged::judged;
use print::{Names, Printer, Scope};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
}
}
}
}
}
}
}
