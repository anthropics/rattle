// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search that `rw` makes in a goal (s4 §4.13): where a term occurs, or what a pattern with unknowns fits.

pub(crate) mod needs;
mod pattern;
mod term;
mod tied;
mod toll;
mod turns;

use crate::matcher::{Binds, Key, Var};
use crate::no::Part;
use crate::walk::{Seeker, Walk};
use crate::{Res, Tc};
use antt_values::{Cx, DefId, Tm, Val};

/// The thing to look for, and how to read the goal for it.
#[derive(Clone, Copy)]
pub struct Target {
    /// a term or a pattern's side, with its type; both are values of [`Search::root`]
    pub a: Val,
    pub ty: Val,
    /// Patterns only: if the plain readings fit nowhere and a call or cases may hide more, try the computed reading as well.
    pub late: bool,
    /// Make the plain reading alone, under [`crate::walk::How::held`].
    pub held: bool,
    /// Terms only: make the computed reading alone, cases included, changed as the turn says.
    pub only: Option<Turn>,
    /// Write the unchanged parts of the body by [`crate::written::How::Folded`] instead of quoting them. A quoted part keeps its `let`s,
    /// ascriptions and coercions, and the types that these state may fail once the term is a variable.
    pub plain: bool,
}

/// A variant of the computed reading.
#[derive(Clone, Copy, PartialEq)]
pub enum Turn {
    /// For a stuck term. Before a call is opened, its arguments are read as written. If the term stands there in the same spelling, the call
    /// stays, only those places count, and [`Found::by_arguments`] is set.
    First,
    /// For the goal that `First` left, in which the motive's variable may stand. A call that stayed can still compute to something that holds
    /// the term, so the parts that name the variable are searched, with such calls opened.
    Second,
    /// The fields of a stuck record are no places.
    Whole,
}

/// What a pattern leaves open, and what the caller wants of its instances.
#[derive(Clone, Default)]
pub struct Pattern {
    /// the term variables, each after those that its type names, and the level parameters
    pub terms: Vec<Var>,
    pub levels: Vec<u32>,
    /// the variables in `⦃ ⦄`, which a look-up may fill
    pub in_brackets: Vec<Key>,
    /// If the matcher let binders through unread and the side is still open, read the place once more, under the binders.
    pub under_binders: bool,
    /// With keys: one instance is wanted, so the plain reading stops at the first that gives them all, is neither late nor misread, and has
    /// nothing waiting. With or without, a reading stops once eight instances have none of these three marks, or 64 are not late.
    pub first_alone: Option<Vec<Key>>,
}

/// What the walk came across. `rw` chooses its next attempt by it, and words its refusals and notes.
#[derive(Default)]
pub struct Counted {
    /// how many places the term occurs at; a shared value counts at each of its places
    pub count: u64,
    /// the first 16 of these, in the form that `walk/told.rs` makes; empty for a pattern
    pub occurrences: Vec<Part>,
    /// the definitions that were opened, first met first, none twice; `where` functions and generated names are left out
    pub exposed: Vec<DefId>,
    /// likewise those whose stuck calls a plain reading left folded
    pub kept: Vec<DefId>,
    /// the first occurrence that only η showed, as a field of a stuck record
    pub in_a_whole_record: Option<Part>,
    /// for each such occurrence, the nearest stuck call that has it among its arguments, none twice: opened, it may take the record apart
    pub kept_around_a_record: Vec<DefId>,
}

/// What [`Search::run`] gives.
#[derive(Default)]
pub struct Found {
    /// For a term that occurs: the goal as a term of [`Search::start`], the occurrences replaced by the motive's variable. It is not checked here.
    pub body: Option<Tm>,
    pub out: Counted,
    /// For a pattern, in the order met: outside in, left to right. Only these fields are set: `terms` (values of [`Search::root`]), `levels`,
    /// - `waiting`: the keys whose values are unchecked, since their types are still open;
