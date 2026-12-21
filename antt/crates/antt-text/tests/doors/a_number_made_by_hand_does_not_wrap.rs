// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Some public functions take a place, a depth or a level as a plain number. Arithmetic on those
//! numbers must not wrap, or the function would go on with another place.
//! Each is held here beside an honest call.

use crate::judged::judged;
use antt_text::print;

use antt_terms::Globals;
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use print::{Names, Printer, Scope};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

fn var(ts: &Terms, i: u32) -> TmId {
    ts.add(Tm::Var(Ix(i)))
}

/// The words with which `call` is refused in the session `g`.
fn refusal_in<T>(g: &Globals, call: impl FnOnce(&Globals) -> T) -> String {
    let Err(panic) = catch_unwind(AssertUnwindSafe(|| call(g))) else {
        return String::from("(it was not refused)");
    };
    let words = panic.downcast_ref::<String>().cloned();
    words.unwrap_or_else(|| (*panic.downcast_ref::<&str>().expect("a message")).into())
}

fn refusal<T>(call: impl FnOnce(&Globals) -> T) -> String {
    refusal_in(
        &judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        call,
    )
}

/// What `ask` says of the scope `[a, b]`, below which one name is reserved.
fn in_a_scope_of_two<T>(g: &Globals, ask: impl FnOnce(&Printer<'_>, &Scope, &Terms) -> T) -> T {
    let ts = g.terms();
    let printer = Printer::new(ts, g.items(), antt_terms::StackBudget::UNLIMITED);
    let names = [Some(ts.name("a")), Some(ts.name("b"))];
    let scope = printer.scope(&names, &[], &[], &[Arc::from("reserved")], &[]);
