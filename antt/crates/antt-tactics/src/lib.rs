









        Made { term, ty: None }
    /// It ends whatever it is given, so it has no ceiling.
    /// It is the prelude's, and its no is not passed over by the run: it may make a last attempt.
    /// It neither evaluates a term of its goal nor builds on it, so it may leave its check to the kernel ([`Tc::leaves_the_check`]).
    /// the defaults of its options
    /// which of them is `steps`
    pub always_ends: bool,
    pub fn of(term: Tm) -> Made {
    pub options: Vec<u64>,
    pub run: &'a dyn Fn(&mut Tc, Given) -> Res<Made>,
    pub steps: Option<usize>,
    pub term: Tm,
    pub tries_again: bool,
    pub ty: Option<Val>,
    pub unread: bool,
    }
#![allow(clippy::type_complexity)]
#![forbid(unsafe_code)]
#[path = "ours.rs"]
// (by its path, so that the files which it lists stand beside it)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The prelude's tactics (docs/elaborator/crates.md): each is a function from a call's task to its answer (s4 §4.13). A tactic reads no text and
//! works on a machine of its own. Nothing here is trusted: the kernel judges the term that comes back.
/// What a tactic gives: a term of the goal, under the call's entries and then a variable for each rest ([`Tc::rest`]); of a shape that states it, its type.
/// What runs a call.
impl Made {
mod calls;
mod clauses;
mod task;
pub mod lemma;
pub mod list;
pub mod matcher;
pub mod motive;
pub mod no;
pub mod ours;
pub mod tc;
pub mod walk;
pub mod written;
pub struct Code<'a> {
pub struct Made {
pub use antt_tree::finding::Kind;
pub use antt_tree::{self as tree, Place};
pub use antt_values as values;
pub use list::{Entry, Function, Given, Head, Is, Opened, Read};
pub use no::{Class, Fields, No, Part, Res};
pub use ours::lemmas_named;
pub use task::{CEILING, Loaded, MOST_STEPS, Rows, Tactics, broke_off};
pub use tc::Tc;
use antt_values::{Tm, Val};
use ours::*;
}
}
}
