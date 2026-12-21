
























            levels,
            may_guess: false,
            peels,
            sides: false,
            terms,
        fields: Vec<Name>,
        frames: Option<u32>,
        HeldBack { on, wanted }
        let wanted = Cell::new(false);
        self.missed.projected
        self.on
        self.terms.iter().find(|it| it.key == key).copied()
        self.wanted.set(true);
        Some(self.terms.iter().find(|it| it.0 == key)?.1)
        Vars {
        }
    /// `search`'s own; the matcher does not touch it.
    /// `Some` in a round of `simp`; `Some(true)`: this place gets no look-up yet.
    /// A blank under binders comes applied to its context. So many leading arguments belong to the variable itself, and are passed over.
    /// a call's node, and the index in `over` of the innermost frame that waits for it, or 0
    /// A constructor pattern meets a literal by the literal's outermost constructor. If unset, it fits unread and raises [`Binds::numeral`].
    /// a pattern's variable whose first frame is a projection
    /// a second try for the sake of a look-up, and the types in sight that may tell a bundle
    /// a variable made by `Tc::rigid`, by its level
    /// A variable, a blank, a stuck form of the cube, or the node of a definition's call. That node still holds its arguments.
    /// a waiting frame, the index of the frame outside it (0: none), and the number of frames from it outward, each argument counted; entry 0 is `(Val::NONE, 0, 0)`
    /// After a no: the match failed at a variable under a projection, so a bundle may have unfolded at the place.
    /// an eliminator or a dimension takes the front of any stuck value whose last frames fit.
    /// an open blank of a list's entry
    /// anything else, by [`crate::Tc::shape`]
    /// Asked in a second reading under `may_guess`, where a variable that is applied to more than distinct bound variables faces a neutral
    /// Asked when a missed projection lies inside a record value, and when a look-up finds what is no record value.
    /// Asked when two eliminators' cases look alike but were written by two definitions; such a late fit waits for this.
    /// Asked, outside types, when a call fits by its arguments and these note a constructor with fields. If it is on and the place
    /// Compares two texts of one lemma (a part with itself, or one side with the other) as they are written: calls stay folded, binders are
    /// computes within 100,000 steps, that fit is set aside for a late match from the pattern's next stage. `None`: not asked.
    /// each definition of which the value is a call at some stage of unfolding, once, the first stage first; a sealed constant or axiom on which it ends is the last
    /// each join in the pattern that names a parameter which is sought, with the level that it met; a no takes none back, but those
    /// eliminator or a dimension fits anything, notes nothing and raises no report.
    /// entered at once, bundles and η at records play no part, and a variable that has a note fits again only if both are the same variable.
    /// entries below this index may be named by `calls`, and are never removed
    /// for each of `defs`, the number of frames at its first call, arguments included; and the number of applications in which the head form ends
    /// Gates the late try of `instance` and `candidate`. `None`: nothing gates it.
    /// Given by `hlevel`: calls are never paired by name, only what they compute to counts, and a variable under an application,
    /// Given, for a second reading: the caller has already put the earlier notes into the pattern, but not into the types in [`Vars::terms`].
    /// Given: a call of a `where` function in the pattern is not paired by name but unfolded. Reported: such a call was met.
    /// Given: a variable that is applied may be settled by another occurrence and then put in. Reported: an applied variable was met in a first reading.
    /// Given: a variable under an eliminator may take the front of a stuck value. Callers also read it as "this fit is late".
    /// Given: no such reading.
    /// Given: once `Tc::steps` is past this, the answer is no, and [`State::cut_short`] is raised.
    /// Given: pattern and place are types that are read only for the notes which they yield, so a variable under an application, an
    /// in the order of the lemma's telescope
    /// innermost first, one for each argument, those of a definition's call included
    /// it has failed at an eliminated variable, whatever its chance
    /// kept by `simp` and the walk
    /// kept by `Tc::look_up`
    /// kept by `Tc::to_spare_work`
    /// Kept here by `rw`; the matcher neither reads nor sets this and the next three.
    /// likewise
    /// likewise for level parameters
    /// Marks it as wanted, and tells whether it is on.
    /// met in a search for bundles are dropped
    /// Not yet wanted.
    /// of a pattern, a bare variable; of a place, a value that is stuck on a blank
    /// of a pattern, stuck on a blank that is none of its variables
    /// of a whole way: definition, number of frames and number of each call, in this order; the matcher fills it, and others leave it empty
    /// of the outermost eliminator among the head form's frames: [`crate::Tc::eliminator`], and the number of frames outside it
    /// one note for each variable that was found, the first found first
    /// Only in the value projected by a nonempty tail of these fields. `frames`: if known, the number of frames that the projected value has in all.
    /// place. If it is on, two λs also bind at domains that fit as pattern and place.
    /// Raised under `may_guess` when a λ of the pattern is held against a call of a definition.
    /// records against stuck values
    /// Reported, for use after a no: an eliminated variable was met at a place where a late fit has a chance.
    /// Reported: a literal was let through against a constructor pattern (`peels` unset).
    /// Reported: the fit rests on reading a stuck value as the record of its fields.
    /// Reported: two λs, two function types or two record types were let through without a look inside.
    /// Set by `search` when it fits a rule to a goal. It admits [`State::guesses`] and raises [`State::met_a_call`].
    /// settling bundles in the types of second-reading notes
    /// Some bound has left work undone, so a failure is not final. Many files raise it.
    /// stuck on a constant; true if it is sealed
    /// stuck on a form of the cube
    /// stuck on this variable, which is none of the pattern's
    /// that frame
    /// the argument
    /// the head form; `None` while the last call has not been unfolded
    /// the level parameters that are to be found
    /// The note for the variable.
    /// the patterns that have fitted once their bundles were put in, with what they came to
    /// the type of the variable when it has those arguments; it may name the variables before it
    /// the value that is this elimination, with all that it stands on
    /// The variable with this key.
    /// the variables in `⦃ ⦄`: one that the place does not show may be found by `Tc::look_up`
    /// what the head form is
    /// where it has failed at a variable that may be settled elsewhere
    /// With `sides` and `may_guess` unset.
    /// … an application, to a term or a dimension
    /// … an eliminator
    Any,
    Anything,
    App(Val),
    AtInstances,
    Blank(BlankId),
    Blank(BlankId),
    ByEta,
    Con(ConId),
    Elim(Val),
    Eliminated,
    eliminated: bool,
    ExtApp(Val),
    Fields {
    fn of(&self, key: Key) -> Option<Var> {
    heads: heads::Kept,
    Lit,
    marks: marks::Kept,
    missed: bundles::Misses,
    NoPattern,
    Proj(Name),
    pub applied: (bool, bool),
    pub arguments: (Vec<u32>, usize),
    pub by_name: OnceCell<Vec<(u32, usize, usize)>>,
    pub by_normal_forms: bool,
    pub calls: Vec<(Val, usize)>,
    pub cut_short: Cell<bool>,
    pub defs: Vec<DefId>,
    pub doubtful: bool,
    pub end: Option<Val>,
    pub fired: Option<&'r HeldBack>,
    pub fn asked(&self) -> bool {
    pub fn missed_a_projection(&self) -> bool {
    pub fn new(on: bool) -> Self {
    pub fn new(terms: &'x [Var], levels: &'x [u32], peels: bool) -> Self {
    pub fn of(&self, key: Key) -> Option<Val> {
    pub frames: Vec<Frame>,
    pub give_up_at: Option<u64>,
    pub guesses: HeldBack,
    pub head: Val,
    pub idle: bool,
    pub in_a_type: bool,
    pub in_brackets: &'r [Key],
    pub instances: HeldBack,
    pub joins: Vec<(Level, Level)>,
    pub kept: usize,
    pub key: Key,
    pub lacked: u32,
    pub last: Last,
    pub last_eliminator: Option<Val>,
    pub last_try: HeldBack,
    pub late: bool,
    pub late: Option<&'r HeldBack>,
    pub levels: &'x [u32],
    pub levels: Vec<(u32, Level)>,
    pub may_fit_late: bool,
    pub may_guess: bool,
    pub met_a_call: bool,
    pub misread: bool,
    pub noted_in: bool,
    pub numeral: bool,
    pub on: bool,
    pub opens_wheres: (bool, bool),
    pub other_roads: HeldBack,
    pub over: Vec<(Val, usize, usize)>,
    pub own: u32,
    pub peels: bool,
    pub refused: Set<Tm>,
    pub round: Option<bool>,
    pub shown_by_eta: bool,
    pub sides: bool,
    pub spared_less: Cell<bool>,
    pub terms: &'x [Var],
    pub terms: Vec<(Key, Val)>,
    pub ty: Val,
    pub under: Option<((u32, u32), u32)>,
    pub unread: bool,
    pub waiting: Vec<Key>,
    pub wanted: Cell<bool>,
    pub whole: Val,
    pub without_eta: bool,
    put_in: Vec<(Val, Val)>,
    Rec,
    Rigid(DefId, bool),
    Rigid(u32),
    Shape(u8),
    types: types::Kept,
    UnderAProjection,
    UnderBinders,
    Unstable,
    values: values::Kept,
    Var(u32),
    ways: way::Kept,
    }
    }
    }
    }
    }
    }
    },
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A *frame* is an argument, projection, elimination or path application on a head. The *stages* of a value are the calls through which
//! a match raises for its caller.
//! and levels. A yes is a proposal, which the caller confirms by typing and conversion; after a no the caller passes on. It solves no
//! and the *second* does. A *late* fit is one that a tactic accepts only when plainer ones have failed.
//! Beside it stand the helpers on values, types and levels that all tactics call.
//! blank, and computes with no note before that has been held to its variable's type. It may be broken off at any step.
//! it unfolds, and its [`Way`] lists them. Two parts fit *unread* if they are let through with no look inside. A *report* is a flag that
//! The matcher (s4 §4.13, "The matcher"): it reads a pattern and a value side by side, and proposes what stands for a lemma's arguments
//! variable or a level. A *bundle* is a record of operations, such as an instance of a class. The *first reading* does not go under binders,
//! Words. The *pattern* holds variables ([`Vars`]); the *place* is the value that it is held against. A *note* records which value stands for a
/// A means that is off at first. A match that could have used it says so, and the tactic may come back with it on.
/// A neutral value or a folded call, taken apart.
/// A summary by which callers index lemmas and pass over those that cannot fit.
/// Means that are on a clock: each is available for 1,000,000 steps from its first use in an attempt ([`crate::Tc::is_still_paid`]).
/// Names a variable of a pattern.
/// One elimination in a spine.
/// Tells the walk in which projections of a stuck value an occurrence may hide.
/// The fuller matches: with η at records, and with what these fields allow.
/// The kind of a head form.
/// The notes of a match, the settings that a caller gives it, and what it reports. Callers carry one from match to match, over the same
/// The result of a second reading: new notes for terms, new notes for levels, and whether some pair of binders did not fit inside.
/// The unfoldings of a value, call by call. `calls.rs` builds and splices these itself. A way holds while no blank in its value is solved.
/// The unknowns of a pattern, and three settings.
/// variables and with no blank solved in between; they clone it, and push notes of their own.
/// What lasts for one call of a tactic.
impl Binds {
impl HeldBack {
impl<'x> Vars<'x> {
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
pub enum Costly {
pub enum Ends {
pub enum Frame {
pub enum Key {
pub enum Last {
pub struct Binds {
pub struct Heads {
pub struct HeldBack {
pub struct LooksUp<'r> {
pub struct Spine {
pub struct State {
pub struct Var {
pub struct Vars<'x> {
pub struct Way {
pub type Noted = (Vec<(Key, Val)>, Vec<(u32, Level)>, bool);
pub use {heads::lasts_may_fit, levels::in_joins};
use antt_values::{BlankId, ConId, DefId, Level, Name, Set, Tm, Val};
use std::cell::{Cell, OnceCell};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
