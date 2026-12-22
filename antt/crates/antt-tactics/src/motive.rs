













            ..self
            false => Part::Absent,
            fields.push(("inside", w.open_here(8)));
            fields.retain(|it| it.0 != "inside");
            None => self.for_a_term(tc),
            Some(pattern) => self.for_a_pattern(tc, pattern),
            start: tied.cx(),
            true => Part::Form("rw-a-walk-was-cut", Vec::new()),
        (plain.body? != computed).then_some(plain.out.count)
        if let Part::Form("rw", fields) = &mut tc.doing {
        let apart = Search {
        let found = apart.for_a_term(tc).ok()?;
        let plain = self.plainly(tc)?;
        let tied = tied::Tied::new(tc, &self, n);
        match self.cut && self.body.is_none() && self.instances.is_empty() {
        match self.pattern {
        std::panic::resume_unwind(stop)
        tied.freed(tc, (found.body?, found.out.count), priced)
        }
        }
        }
        };
    ///
    /// - `doubtful`: the type of such a value did not match its key's;
    /// - `idle`: one instance is wanted, and a key stands for the whole place;
    /// - `late`: the matcher ranks the fit so, or only a reading with cases showed it.
    /// - `misread`: the reading under binders was a misfit, or what it added did not stand;
    /// - `waiting`: the keys whose values are unchecked, since their types are still open;
    /// [`Turn::First`] left a call folded for what its arguments hold
    /// `None` if no occurrence stays free. The caller sets the bound on steps and checks the result.
    /// `priced`: each check is charged by the body's size too, so that a large and tangled goal meets that bound early.
    /// a later reading did not come to its end
    /// a term or a pattern's side, with its type; both are values of [`Search::root`]
    /// ascriptions and coercions, and the types that these state may fail once the term is a variable.
    /// For a body with `n` occurrences that is ill typed: the body, of `start`, with the term put back just where typing demands it, and the
    /// For a note: how many occurrences the plain reading shows, if it shows some and its body differs from `computed`, which `run` gave.
    /// For a pattern, in the order met: outside in, left to right. Only these fields are set: `terms` (values of [`Search::root`]), `levels`,
    /// For a stuck term. Before a call is opened, its arguments are read as written. If the term stands there in the same spelling, the call
    /// For a term that occurs: the goal as a term of [`Search::start`], the occurrences replaced by the motive's variable. It is not checked here.
    /// for each such occurrence, the nearest stuck call that has it among its arguments, none twice: opened, it may take the record apart
    /// For the goal that `First` left, in which the motive's variable may stand. A call that stayed can still compute to something that holds
    /// how many places the term occurs at; a shared value counts at each of its places
    /// how many places were of unknown type, and so could not be confirmed
    /// If nothing waits and the side is closed once the values are put in, it was found to convert with the place.
    /// If the matcher let binders through unread and the side is still open, read the place once more, under the binders.
    /// It refuses cases that are too large to write, and an occurrence beneath a form of the cube that cannot be rebuilt.
    /// likewise those whose stuck calls a plain reading left folded
    /// Make the plain reading alone, under [`crate::walk::How::held`].
    /// nothing waiting. With or without, a reading stops once eight instances have none of these three marks, or 64 are not late.
    /// number of such places. Their order does not matter: if several smallest choices serve, all that any of them puts back is put back.
    /// Patterns only: if the plain readings fit nowhere and a call or cases may hide more, try the computed reading as well.
    /// Reads the goal in one way after another until something is found; if nothing is, the plain reading's account is given. A term: computed
    /// stays, only those places count, and [`Found::by_arguments`] is set.
    /// Terms only: make the computed reading alone, cases included, changed as the turn says.
    /// the context of the call
    /// the definitions that the call's list names, whose calls are opened
    /// the definitions that were opened, first met first, none twice; `where` functions and generated names are left out
    /// The fields of a stuck record are no places.
    /// the first 16 of these, in the form that `walk/told.rs` makes; empty for a pattern
    /// the first near miss: a key and the value, of [`Search::root`], that failed the key's type
    /// the first occurrence that only η showed, as a field of a stuck record
    /// The look has [`crate::walk::IN_THE_CASES`] steps.
    /// the places of `box` forms, which no search enters
    /// the term variables, each after those that its type names, and the level parameters
    /// the term, so the parts that name the variable are searched, with such calls opened.
    /// the variables in `⦃ ⦄`, which a look-up may fill
    /// What a refusal has to add if the search found nothing and did not look everywhere.
    /// where the walk begins: `root`, and for a term the motive's variable on top
    /// with cases, plain, plain with cases. A pattern: plain, with cases, computed, and as a last try by the matcher's other roads.
    /// With keys: one instance is wanted, so the plain reading stops at the first that gives them all, is neither late nor misread, and has
    /// Write the unchanged parts of the body by [`crate::written::How::Folded`] instead of quoting them. A quoted part keeps its `let`s,
    cut: bool,
    done.unwrap_or_else(|stop| {
    First,
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| w.over(tc, goal)));
    pub a: Val,
    pub body: Option<Tm>,
    pub by_arguments: bool,
    pub count: u64,
    pub exposed: Vec<DefId>,
    pub first_alone: Option<Vec<Key>>,
    pub fn each_by_itself(self, tc: &mut Tc, n: u32, priced: bool) -> Option<(Tm, u64)> {
    pub fn in_plain_sight(self, tc: &mut Tc, computed: Tm) -> Option<u64> {
    pub fn run(self, tc: &mut Tc) -> Res<Found> {
    pub fn says_if_cut(&self) -> Part {
    pub goal: Val,
    pub held: bool,
    pub in_a_whole_record: Option<Part>,
    pub in_brackets: Vec<Key>,
    pub instances: Vec<Binds>,
    pub kept: Vec<DefId>,
    pub kept_around_a_record: Vec<DefId>,
    pub late: bool,
    pub levels: Vec<u32>,
    pub occurrences: Vec<Part>,
    pub only: Option<Turn>,
    pub opened: &'x [DefId],
    pub out: Counted,
    pub passed_over: Option<(Key, Val)>,
    pub pattern: Option<&'x Pattern>,
    pub plain: bool,
    pub root: Cx,
    pub skipped: Vec<Part>,
    pub start: Cx,
    pub target: Target,
    pub terms: Vec<Var>,
    pub ty: Val,
    pub under_binders: bool,
    pub untyped: u32,
    Second,
    Whole,
    }
    }
    }
    }
    })
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The search that `rw` makes in a goal (s4 §4.13): where a term occurs, or what a pattern with unknowns fits.
/// A variant of the computed reading.
/// One search of the type `goal`.
/// that were open at that place.
/// The thing to look for, and how to read the goal for it.
/// The walk over the goal. If a limit unwinds through it, the form `rw` in `tc.doing` gets the field `inside`: the first eight definitions
/// What [`Search::run`] gives.
/// What a pattern leaves open, and what the caller wants of its instances.
/// What the walk came across. `rw` chooses its next attempt by it, and words its refusals and notes.
fn telling_what_is_open<S: Seeker>(tc: &mut Tc, w: &mut Walk<S>, goal: Val) -> Res<Option<Tm>> {
impl Found {
impl Search<'_> {
mod pattern;
mod term;
mod tied;
mod toll;
mod turns;
pub enum Turn {
pub struct Counted {
pub struct Found {
pub struct Pattern {
pub struct Search<'x> {
pub struct Target {
pub(crate) mod needs;
use antt_values::{Cx, DefId, Tm, Val};
use crate::matcher::{Binds, Key, Var};
use crate::no::Part;
use crate::walk::{Seeker, Walk};
use crate::{Res, Tc};
}
}
}
}
}
}
}
}
}
