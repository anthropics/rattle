// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The matcher (s4 §4.13, "The matcher"): it reads a pattern and a value side by side, and proposes what stands for a lemma's arguments
//! and levels. A yes is a proposal, which the caller confirms by typing and conversion; after a no the caller passes on. It solves no
//! blank, and computes with no note before that has been held to its variable's type. It may be broken off at any step.
//! Beside it stand the helpers on values, types and levels that all tactics call.
//!
//! Words. The *pattern* holds variables ([`Vars`]); the *place* is the value that it is held against. A *note* records which value stands for a
//! variable or a level. A *bundle* is a record of operations, such as an instance of a class. The *first reading* does not go under binders,
//! and the *second* does. A *late* fit is one that a tactic accepts only when plainer ones have failed.
//! A *frame* is an argument, projection, elimination or path application on a head. The *stages* of a value are the calls through which
//! it unfolds, and its [`Way`] lists them. Two parts fit *unread* if they are let through with no look inside. A *report* is a flag that
//! a match raises for its caller.

mod bundles;
mod cube;
mod entries;
mod eta;
mod fit;
mod framed;
mod heads;
mod kept;
mod levels;
mod marks;
mod stages;
mod types;
mod under;
mod values;
mod way;

pub use {heads::lasts_may_fit, levels::in_joins};

use antt_values::{BlankId, ConId, DefId, Level, Name, Set, Tm, Val};
use std::cell::{Cell, OnceCell};

/// Names a variable of a pattern.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    /// an open blank of a list's entry
    Blank(BlankId),
    /// a variable made by `Tc::rigid`, by its level
    Rigid(u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Var {
    pub key: Key,
    /// A blank under binders comes applied to its context. So many leading arguments belong to the variable itself, and are passed over.
    pub own: u32,
    /// the type of the variable when it has those arguments; it may name the variables before it
    pub ty: Val,
}

/// The unknowns of a pattern, and three settings.
#[derive(Clone, Copy)]
pub struct Vars<'x> {
    /// in the order of the lemma's telescope
    pub terms: &'x [Var],
    /// the level parameters that are to be found
    pub levels: &'x [u32],
    /// Compares two texts of one lemma (a part with itself, or one side with the other) as they are written: calls stay folded, binders are
    /// entered at once, bundles and η at records play no part, and a variable that has a note fits again only if both are the same variable.
    pub sides: bool,
    /// A constructor pattern meets a literal by the literal's outermost constructor. If unset, it fits unread and raises [`Binds::numeral`].
    pub peels: bool,
    /// Set by `search` when it fits a rule to a goal. It admits [`State::guesses`] and raises [`State::met_a_call`].
    pub may_guess: bool,
}

impl<'x> Vars<'x> {
    /// With `sides` and `may_guess` unset.
    pub fn new(terms: &'x [Var], levels: &'x [u32], peels: bool) -> Self {
        Vars {
            terms,
            levels,
            sides: false,
            peels,
            may_guess: false,
        }
    }

    /// The variable with this key.
    fn of(&self, key: Key) -> Option<Var> {
        self.terms.iter().find(|it| it.key == key).copied()
    }
}

/// The notes of a match, the settings that a caller gives it, and what it reports. Callers carry one from match to match, over the same
/// variables and with no blank solved in between; they clone it, and push notes of their own.
#[derive(Clone, Default)]
pub struct Binds {
    /// one note for each variable that was found, the first found first
    pub terms: Vec<(Key, Val)>,
    /// likewise for level parameters
    pub levels: Vec<(u32, Level)>,
    /// each join in the pattern that names a parameter which is sought, with the level that it met; a no takes none back, but those
    /// met in a search for bundles are dropped
    pub joins: Vec<(Level, Level)>,
    /// Reported: two λs, two function types or two record types were let through without a look inside.
    pub unread: bool,
    /// Reported: a literal was let through against a constructor pattern (`peels` unset).
    pub numeral: bool,
    /// Given, for a second reading: the caller has already put the earlier notes into the pattern, but not into the types in [`Vars::terms`].
    pub noted_in: bool,
    /// Given: pattern and place are types that are read only for the notes which they yield, so a variable under an application, an
    /// eliminator or a dimension fits anything, notes nothing and raises no report.
    pub in_a_type: bool,
    /// Kept here by `rw`; the matcher neither reads nor sets this and the next three.
    pub waiting: Vec<Key>,
    pub doubtful: bool,
    pub misread: bool,
    pub idle: bool,
    /// Given by `hlevel`: calls are never paired by name, only what they compute to counts, and a variable under an application,
    /// an eliminator or a dimension takes the front of any stuck value whose last frames fit.
    pub by_normal_forms: bool,
    /// Given: a call of a `where` function in the pattern is not paired by name but unfolded. Reported: such a call was met.
    pub opens_wheres: (bool, bool),
    /// Given: a variable under an eliminator may take the front of a stuck value. Callers also read it as "this fit is late".
    pub late: bool,
    /// Reported: the fit rests on reading a stuck value as the record of its fields.
    pub shown_by_eta: bool,
    /// Given: no such reading.
    pub without_eta: bool,
    /// Reported, for use after a no: an eliminated variable was met at a place where a late fit has a chance.
    pub may_fit_late: bool,
    /// Given: a variable that is applied may be settled by another occurrence and then put in. Reported: an applied variable was met in a first reading.
    pub applied: (bool, bool),
    /// Given: once `Tc::steps` is past this, the answer is no, and [`State::cut_short`] is raised.
    pub give_up_at: Option<u64>,
    /// where it has failed at a variable that may be settled elsewhere
    missed: bundles::Misses,
    /// it has failed at an eliminated variable, whatever its chance
    eliminated: bool,
    /// the patterns that have fitted once their bundles were put in, with what they came to
    put_in: Vec<(Val, Val)>,
}

impl Binds {
    /// The note for the variable.
    pub fn of(&self, key: Key) -> Option<Val> {
        Some(self.terms.iter().find(|it| it.0 == key)?.1)
    }

    /// After a no: the match failed at a variable under a projection, so a bundle may have unfolded at the place.
    pub fn missed_a_projection(&self) -> bool {
        self.missed.projected
    }
}

/// Means that are on a clock: each is available for 1,000,000 steps from its first use in an attempt ([`crate::Tc::is_still_paid`]).
#[derive(Clone, Copy)]
pub enum Costly {
    /// a second try for the sake of a look-up, and the types in sight that may tell a bundle
    AtInstances,
    /// records against stuck values
    ByEta,
    /// settling bundles in the types of second-reading notes
