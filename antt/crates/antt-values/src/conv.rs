// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversion. It is typed, but a type is made only where η asks for it or a variable is bound.
//!
//! Two calls of one definition are first compared by their arguments (an attempt, whose no is never the answer); else
//! the later definition is unfolded. The last premise of a rule is taken up in a loop, and what may still decide
//! after a no waits on a stack of goals.
//!
//! Where a blank stands in the way the host is asked. A pair that must wait answers no and is parked; the places
//! beside it go on if their types do not name it.

use crate::bitset::BitSet;
use crate::blank::Open;
use crate::cube::FIELDS;
use crate::globals::{DataId, DefId};
use crate::hash::Set;
use crate::level::FIRST_BLANK;
use crate::limit::{Limit, limit, narrow};
use crate::machine::{Exact, FEW, Machine};
use crate::read::Ren;
use crate::scope::{Entry, Scope};
use crate::term::{BlankId, Level, Levels, Node, Tm};
use crate::value::*;
use crate::view::Stopped;
use std::cmp::Ordering;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};

/// Attempts on a path beneath one that failed.
const TRIES: u8 = 64;
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
const AT_ONCE: u64 = 64;
/// From so many goals on, not every unfolded pair is remembered.
const MANY: usize = 1 << 12;
/// The room for goals, and for types to make.
const MOST: usize = 1 << 26;
/// The room for binders in a row with which a comparison of function types begins.
const RUN: usize = 32;
/// The work from which a yes, and an attempt's no, is remembered.
const WORTH: [u64; 2] = [8, 8];

/// A table keyed by two words. It forgets all when it is full.
#[derive(Default)]
pub struct Pairs(Exact<2>);

impl Pairs {
    const MOST: usize = 1 << 21;

    #[inline]
    pub fn get(&self, a: Val, b: Val) -> Option<Val> {
        self.0.find([a.0, b.0]).map(Val)
    }

    /// The same of a table that only spares work.
    #[inline]
    fn recall(&self, a: Val, b: Val) -> Option<Val> {
        self.get(a, b).filter(|_| !cfg!(antt_plain_way))
    }

    pub fn put(&mut self, a: Val, b: Val, v: Val) {
        if self.0.len() >= Self::MOST {
            self.0.clear();
        }
        self.0.put([a.0, b.0], v.0);
    }
}

/// Where the type of a judgment is to be had.
#[derive(Clone, Copy)]
pub enum How<'h> {
    Given(Val),
    /// the domain at argument k of an application or a constant
    Arg(Val, u32),
    /// entry k of a telescope of the type, at these entries
    Entry(Ty, u32, u32, Run<'h>),
    /// what is left of the function type after these arguments
    Cod(Ty, Run<'h>),
    /// of the entries at this level of two values of a blank
    Place(Val, Val, u32),
}

/// A place in `State::types_to_make`.
#[derive(Clone, Copy, PartialEq)]
pub struct Ty(pub u32);

/// The two sides are types.
pub const SORT: Ty = Ty(u32::MAX);

#[derive(Clone, Copy)]
pub struct Cx {
    /// no variable in hand has this level or a greater one
    pub depth: u32,
    /// the flags of the dimension and cofibration variables in hand
    used: u32,
    /// how many solutions there were when `tries` was whole
    since: u32,
    tries: u8,
    /// inside an attempt
    flex: bool,
    /// nothing is solved or parked: the sides are compared as they stand
    dry: bool,
    /// beneath two calls that were unfolded for want of a blank: the first wait ends the comparison
    stops: bool,
    /// at a horizon (lib.rs): nothing is put off for its cost
    pub late: bool,
    /// names what the host may do
    stage: u32,
    /// the number of the binders that this comparison opens, if it may keep something
    opens: u32,
    /// a place that may solve what is wanted here is still to come
    ahead: bool,
    /// the kernel will make the same comparison
    leave: bool,
}

impl Cx {
    /// Nothing will be computed with what rests on the pair in hand.
    fn leaves(self) -> bool {
        self.leave && !self.dry && !self.ahead
    }

    fn attempt(self, tries: u8) -> Cx {
        let (flex, dry) = (true, true);
        Cx {
            flex,
            dry,
            tries,
            ..self
        }
    }
}

#[derive(Clone, Copy)]
pub struct Judgment {
    pub cx: Cx,
    ty: Ty,
    pub a: Val,
    pub b: Val,
    /// the sides as the comparison met them
    pub met: [Val; 2],
    /// the type has been looked at, and η does not act yet
    looked: bool,
    /// how often the sides have been unfolded side by side, and from when on their head forms are tried again
    layers: u32,
    wait: u32,
    /// `as_functions` has not decided these sides
    asked: bool,
    /// how often an attempt on these sides has been given up
    given_up: u32,
    /// the sides have one type only if a place holds that waits
    behind: bool,
}

impl Judgment {
    /// The sides are types.
    pub fn types(self) -> bool {
        self.ty == SORT
    }
}

fn judge(cx: Cx, ty: Ty, a: Val, b: Val) -> Step {
    Next(judgment(cx, ty, a, b))
}

fn judgment(cx: Cx, ty: Ty, a: Val, b: Val) -> Judgment {
    let (looked, layers, wait, asked, given_up) = (false, 0, 0, false, 0);
    Judgment {
        cx,
        ty,
        a,
        b,
        met: [a, b],
        looked,
        layers,
        wait,
        asked,
        given_up,
        behind: false,
    }
}

enum Step {
    Done(bool),
    Next(Judgment),
}
use Step::*;

#[derive(Clone, Copy, PartialEq)]
enum Then {
    Nothing,
    /// the sides are stuck, and η may still make them equal
    Eta,
    Unfold,
    /// the same after the arguments of two fields that are equal as functions
    Layer,
    /// the sides were unfolded for want of a blank, and wait folded if something beneath waits
    Fold,
}

/// What a comparison may wait for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum On {
    Blank(BlankId),
    /// a level blank, by its parameter
    Level(u32),
}

impl On {
    fn word(self) -> Val {
        match self {
            On::Blank(b) => Val::nat(u64::from(b.0) << 1),
            On::Level(l) => Val::nat(u64::from(l) << 1 | 1),
        }
    }

    fn of(word: Val) -> On {
        match word.0 >> 1 {
            n if n & 1 == 0 => On::Blank(BlankId((n >> 1) as u32)),
            n => On::Level((n >> 1) as u32),
        }
    }
}

/// A comparison that waits. With no type the sides are types.
#[derive(Clone, Copy)]
pub struct Pair {
    pub depth: u32,
    pub ty: Val,
    pub a: Val,
    pub b: Val,
    /// the host's word for the reason
    pub why: u8,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Answer {
    Holds,
    Waits,
    Differs,
}
use Answer::*;

/// The reasons that conversion gives itself; the host's lie above.
pub const TYPE_NOT_KNOWN: u8 = 0;
pub const LEVELS_APART: u8 = 1;

/// What the host says of a pair in which a blank heads or blocks a side.
pub enum Said {
    Is(bool),
    /// for what it has noted, for this reason
    Waits(u8),
    /// these are compared in its place
    Again(Val, Val),
    Eta,
    /// as conversion goes on by itself
    GoesOn,
}

/// Whoever compares values in which blanks may stand.
pub trait Host<'h>: Sized {
    fn machine(&self) -> &Machine<'h>;
    fn machine_mut(&mut self) -> &mut Machine<'h>;
    fn blank(conv: &mut Conv<'_, 'h, Self>, it: Judgment) -> Said;
    /// Two levels that differ, one of them open. If the equation waits, the host keeps it.
    fn levels(&mut self, l: Level, m: Level) -> Answer;
    fn park(&mut self, pair: Pair, on: &[On]);
    /// Runs what solutions have let through. No: something of it failed, and the comparison is given up.
    fn catch_up(&mut self) -> bool;
    /// Of a pair with nothing open that may be left to the kernel: whether it is to be compared all the same.
    fn keeps(conv: &mut Conv<'_, 'h, Self>, it: Judgment) -> bool;
    /// The kernel's word on the comparison in hand, which is long and has nothing open. None: it is to be made here.
    /// `share`: the work that the question may take to read; `None` if that was too little.
    fn judges(&mut self, share: &mut Option<u64>) -> Option<bool>;
    /// No, if that is seen at once.
    fn may_judge(&mut self) -> bool;
    /// A tactic would choose it, if it were left open.
    fn would_be_chosen(&self, _: BlankId) -> bool {
        false
    }
    /// No later stage will take up what waits.
    fn is_last(&self) -> bool {
        false
    }
    /// See [`Conv::look`].
    fn types_first(_: &mut Conv<'_, 'h, Self>, _: Judgment) {}
    /// Two calls of one definition have met, and an argument may be an open blank.
    fn calls_have_met(&mut self, _depth: u32, _both: [Val; 2]) {}
}

/// With no host a blank is compared as it stands.
impl<'h> Host<'h> for Machine<'h> {
    fn machine(&self) -> &Machine<'h> {
        self
    }
    fn machine_mut(&mut self) -> &mut Machine<'h> {
        self
    }
    fn blank(_: &mut Conv<'_, 'h, Self>, _: Judgment) -> Said {
        unreachable!()
    }
    fn levels(&mut self, _: Level, _: Level) -> Answer {
        unreachable!()
    }
    fn park(&mut self, _: Pair, _: &[On]) {
        unreachable!()
    }
    fn catch_up(&mut self) -> bool {
        unreachable!()
    }
    fn keeps(_: &mut Conv<'_, 'h, Self>, _: Judgment) -> bool {
        unreachable!()
    }
    fn judges(&mut self, _: &mut Option<u64>) -> Option<bool> {
        unreachable!()
    }
    fn may_judge(&mut self) -> bool {
        unreachable!()
    }
}

pub struct Conv<'a, 'h, H> {
    pub host: &'a mut H,
    heap: PhantomData<&'h ()>,
}

impl<'h, H: Host<'h>> Deref for Conv<'_, 'h, H> {
    type Target = Machine<'h>;
    #[inline(always)]
    fn deref(&self) -> &Machine<'h> {
        self.host.machine()
    }
}

impl<'h, H: Host<'h>> DerefMut for Conv<'_, 'h, H> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Machine<'h> {
        self.host.machine_mut()
    }
}

/// What a no means.
#[derive(Clone, Copy, PartialEq, Default)]
enum Wait {
    #[default]
    Not,
    /// the pair holds when what was parked beneath it holds
    Parts,
    /// the pair is to be parked in the place of that
    Whole,
}

/// What becomes of a goal, whatever is under way above it.
#[derive(Clone, Copy, PartialEq)]
enum Cut {
    Holds,
    /// its type may come to have one element
    Stands(BlankId),
    Eta,
    /// its attempt is given up
    GivesUp,
    /// the comparison is given up
    All,
    /// it is put off, since it costs much and something in it is open
    Dear,
    /// it is long, and nothing in it is open
    Long,
}

/// Does conversion tell the elements of a type apart, now and under every solution?
#[derive(Clone, Copy, PartialEq)]
pub enum Reads {
    Yes,
    /// it has one element
    One,
    /// it has one at most, and η gives none: an empty type stands in it
    AtMostOne,
    Open(BlankId),
    /// that shows only under η
    Other,
}

/// A judgment that holds if the one in hand does, and what to do if that one fails.
#[derive(Clone, Copy)]
struct Goal {
    /// an attempt on its sides has failed
    failed: bool,
    it: Judgment,
    then: Then,
    work: u64,
    judged: u64,
    from: Marks,
}

/// How long `met` and `parked` were, and the counts of `owed` and `passed`.
#[derive(Clone, Copy)]
struct Marks {
    met: u32,
    parked: u32,
    owed: u32,
    passed: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct Mark(
    [usize; 6],
    Marks,
    (usize, u64),
    ([Val; 2], u64),
    (bool, u64, usize),
    Option<(usize, Cut)>,
);

/// How many formers a look for a type's one element goes through.
const FORMERS: u32 = 256;
const UNTYPED: Val = Val(1);
/// A mark on a yes that is kept: nothing was solved for it, and it passed over a blank at a type with one element, so a comparison
/// that may solve has to be made anew.
const PASSED: u64 = 4;
/// The same: it may rest on an empty type.
const EMPTY: u64 = 8;
/// The work that a look at a type may take where it may turn out not to be needed.
const GLANCE: u64 = 1 << 12;
/// The work after which an attempt is given up, if it has been so often before.
fn patience(given_up: u32) -> u64 {
    GLANCE << (2 * given_up).min(40)
}

/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: soon if the sides are
/// closed, later if not, since these may meet above what the head forms would open.
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
/// The work that a comparison in which something is open may take at first while the text is read. Two fields get as much
/// to be found equal as functions, and two sides that took as much are kept in the tables.
const SHARE: u64 = 1 << 16;
/// The work after which a comparison with nothing open is asked of the kernel.
const LONG: u64 = 1 << 19;
/// The same of how deep one of its steps nests.
const DEEP: u32 = 100_000;
/// Of a long comparison, this many first goals are remembered.
const FRONT: usize = 64;
/// The work that a first trial of head forms may take.
const TRIAL: u64 = 1 << 14;

#[derive(Default)]
pub struct State<'h> {
    /// the attempt of the goal on top has been given up
    gave_up: bool,
    /// fields of calls that were met applied: the application, or ⊥ once they have been tried as functions
    applied: Pairs,
    /// what `principal_of` found under many frames
    pub(crate) heads: Pairs,
    /// after a trial that was cut short: the work before which none begins, and the least that the next may take
    trials: (u64, u64),
    /// the outermost attempt's goal, and the work at which it is given up
    attempt: (usize, u64),
    /// for words: the blanks without which the comparisons under way have gone on
    pub(crate) lacking: Vec<crate::blank::Lacked>,
    /// the types of neutrals that wait
    pub types: Pairs,
    /// what `greatest_atom` found
    pub atoms: Pairs,
    /// what `ground` found
    pub grounds: Pairs,
    /// `ground` computes what it meets; the work from which it may again, and how much it may take
    pub grounding: bool,
    pub trees: (u64, u64),
    /// what `clauses` found
    pub clauses: Pairs,
    /// of record types, whether they were seen to have one element
    units: Pairs,
    /// what `descend` came to
    landed: Pairs,
    /// equal values; 1 if the comparison read the type, and then `typed` has the second with that type
    yes: Pairs,
    typed: Pairs,
    /// values that were found different; 1 if an attempt found that
    no: Pairs,
    /// stuck values that congruence does not make equal; 1 if an attempt found that
    apart: Pairs,
    types_to_make: Vec<(How<'h>, Val)>,
    goals: Vec<Goal>,
    /// the goals below this place are not at a type that is seen to have one element
    looked: usize,
    /// the goals below this place imply the congruences under way
    read: usize,
    cut: Option<(usize, Cut)>,
    judged: u64,
    /// of types, what `reads` found
    reading: Pairs,
    /// the comparison in hand, and the work at which it is put off; what each may take the next time
    walk: ([Val; 2], u64),
    /// nothing of it is put off any more; the work at which it is long; the place of its first goal
    long: (bool, u64, usize),
    /// pairs that are equal if the long comparison holds
    follows: Vec<[Val; 3]>,
    shares: Pairs,
    /// pairs that waited, until the next solution
    waited: Pairs,
    /// what `forced_of` found
    pub(crate) forced: Pairs,
    /// the open blanks and levels on which the answer in hand rests
    met: Vec<On>,
    /// each with its part of `met`
    parked: Vec<(Pair, u32, u32)>,
    /// where `met_once` last ran, ascending, with the size that it left
    once: Vec<(u32, usize)>,
    wait: Wait,
    why: u8,
    /// the places of the layer that waited last which have not held; and that layer's pair, with the right side as it is parked
    unheld: Vec<usize>,
    rest: [Val; 3],
    /// how many level equations were handed to the host
    owed: u32,
    /// how often a comparison that solves nothing has passed over a blank at a type with one element
    passed: u32,
    /// an empty type has been met, here or perhaps by the kernel, so a yes or a no may rest on how its elements were compared
    passed_empty: bool,
    /// For messages: a stop is noted only if at most this many allowances are running.
    listens: u32,
    /// the work spent at the last stop that was noted, and the two calls that were being compared then
    unfinished: (u64, Option<Unfinished>),
    /// the goals that are on their other road, each with its place among the others
    roads: Vec<(usize, Goal)>,
}

/// Two calls of one definition whose arguments were not found equal.
#[derive(Clone, Copy)]
pub struct Unfinished {
    pub depth: u32,
    pub calls: [Val; 2],
}

impl State<'_> {
    pub fn reset(&mut self) {
        for table in [
            &mut self.types,
            &mut self.atoms,
            &mut self.forced,
            &mut self.grounds,
            &mut self.clauses,
            &mut self.landed,
            &mut self.heads,
            &mut self.applied,
            &mut self.units,
            &mut self.yes,
            &mut self.typed,
            &mut self.no,
            &mut self.apart,
            &mut self.reading,
            &mut self.waited,
            &mut self.shares,
        ] {
            table.0.clear();
        }
        (self.grounding, self.trees, self.passed_empty) = (false, (0, 0), false);
        self.types_to_make.clear();
        self.types_to_make.shrink_to(FEW);
        self.lacking.clear();
        self.goals.clear();
        self.goals.shrink_to(FEW);
        self.met.clear();
        self.met.shrink_to(FEW);
        self.parked.clear();
        self.parked.shrink_to(FEW);
        self.once.clear();
        self.once.shrink_to(FEW);
        (self.looked, self.read, self.cut, self.wait) = (0, 0, None, Wait::Not);
        (self.gave_up, self.trials) = (false, (0, 0));
        self.walk = ([Val::NONE; 2], u64::MAX);
        (self.listens, self.unfinished) = Default::default();
        self.roads.clear();
    }

    pub(crate) fn words(&self) -> usize {
        let some = [
            &self.types,
            &self.yes,
            &self.no,
            &self.apart,
            &self.typed,
            &self.waited,
        ];
        // (a list that grows holds up to three times its length)
        let lists = size_of_val(&self.goals[..]) + size_of_val(&self.types_to_make[..]);
        some.iter().map(|it| it.0.words()).sum::<usize>() + 3 * lists / 8
    }

    fn back_to(&mut self, from: Marks) {
        self.met.truncate(from.met as usize);
        self.parked.truncate(from.parked as usize);
        while self.once.pop_if(|it| it.0 >= from.met).is_some() {}
        (self.wait, self.rest) = (Wait::Not, Default::default());
    }

    pub(crate) fn mark(&self) -> Mark {
        let places = [
            self.types_to_make.len(),
            self.goals.len(),
            self.looked,
            self.read,
            self.roads.len(),
            self.lacking.len(),
        ];
        let (attempt, walk, long) = (self.attempt, self.walk, self.long);
        Mark(places, self.marks(), attempt, walk, long, self.cut)
    }

    /// After a comparison that was cut short.
    pub(crate) fn cut_to(&mut self, Mark(places, marks, attempt, walk, long, cut): Mark) {
        let [types, goals, looked, read, roads, lacking] = places;
        self.roads.truncate(roads);
        self.lacking.truncate(lacking);
        (self.attempt, self.walk, self.long) = (attempt, walk, long);
        self.types_to_make.truncate(types);
        self.goals.truncate(goals);
        (self.looked, self.read, self.cut) = (looked, read, cut);
        self.back_to(marks);
    }

    /// Each once.
    fn met_since(&self, from: Marks) -> Vec<Val> {
        let mut all = Vec::from_iter(self.met[from.met as usize..].iter().map(|on| on.word()));
        all.sort_unstable_by_key(|it| it.0);
        all.dedup();
        all
    }

    /// Drops repeats from a long list of what was met since `from`. Each parked pair keeps the first of each entry in its own range.
    fn met_once(&mut self, from: Marks) {
        if self.met.len() <= from.met as usize + RUN {
            return;
        }
        // (again only when it has doubled, so that nothing is written more than a few times)
        let size = |it: &Self| it.met.len() + it.parked.len() - (from.met + from.parked) as usize;
        let mut done = 0;
        while let Some(it) = self.once.pop_if(|it| it.0 >= from.met) {
            done = done.max(it.1);
        }
        if size(self) < 2 * done {
            return self.once.push((from.met, done.min(size(self))));
        }
        let all = self.met.split_off(from.met as usize);
        let part = |a: u32, b: u32| all[(a - from.met) as usize..(b - from.met) as usize].iter();
        let (mut seen, mut at) = (Set::default(), from.met);
        for (_, first, end) in &mut self.parked[from.parked as usize..] {
            assert!(at <= *first && *first <= *end);
            (self.met).extend(part(at, *first).filter(|on| seen.insert(on.word())));
            let (its, mut own) = (part(*first, *end), Set::default());
            (at, *first) = (*end, self.met.len() as u32);
            seen.extend(its.clone().map(|on| on.word()));
            self.met.extend(its.filter(|on| own.insert(on.word())));
            *end = self.met.len() as u32;
        }
        let rest = part(at, from.met + all.len() as u32);
        self.met.extend(rest.filter(|on| seen.insert(on.word())));
        self.once.push((from.met, size(self)));
    }

    fn fewer_goals(&mut self) {
        self.looked = self.looked.min(self.goals.len());
        self.read = self.read.min(self.goals.len());
    }

    fn marks(&self) -> Marks {
        Marks {
            met: narrow(self.met.len()),
            parked: self.parked.len() as u32,
            owed: self.owed,
            passed: self.passed,
        }
    }
}

#[inline(always)]
fn same(a: Val, b: Val) -> bool {
    a == b
}

fn is_frame(kind: Kind) -> bool {
    kind.tag() == Tag::Flex
}

impl<'h> Machine<'h> {
    /// `a ≡ b : ty` as they stand, where every variable in hand has a level below `depth`.
    pub fn conv(&mut self, depth: usize, ty: Val, a: Val, b: Val) -> bool {
        same(a, b) || Conv::new(self).ask(depth as u32, [ty, a, b]).is_ok()
    }

    /// For a comparison of these as they stand.
    pub fn outermost(&self, depth: u32, all: [Val; 3]) -> Cx {
        Cx {
            depth,
            used: all.iter().fold(0, |used, v| used | v.flags()) as u32,
            since: self.moves(),
            tries: TRIES,
            flex: false,
            dry: true,
            stops: false,
            late: false,
            stage: 0,
            opens: 0,
            ahead: false,
            leave: false,
        }
    }

    /// The same; none, if it is long.
    pub fn conv_unless_long(&mut self, depth: usize, [ty, a, b]: [Val; 3]) -> Option<bool> {
        let most = self.meter.nests_no_more_than(DEEP);
        let lowered = (self.meter.mark().1 / 3).saturating_add(DEEP) < most;
        let found = self.catch(|m| m.within(LONG, |m| m.conv(depth, ty, a, b)));
        self.meter.nests_at_most(most);
        match found {
            Err(Stopped::Limit(Limit::Nesting)) if lowered => None,
            found => found.unwrap_or_else(|stopped| stopped.go_on()),
        }
    }

    /// As types, pretypes or binder sorts.
    pub fn conv_ty(&mut self, depth: usize, a: Val, b: Val) -> bool {
        self.conv(depth, Val::NONE, a, b)
    }

    /// `env` is on top of the stack; the caller puts `sp` back.
    pub fn conv_tele(
        &mut self,
        depth: usize,
        mut env: Env,
        tele: &[Tm],
        a: Run<'h>,
        b: Run<'h>,
    ) -> bool {
        tele.iter()
            .zip(a.iter().zip(b.iter()))
            .all(|(&ty, (x, y))| {
                let ok = same(x, y) || {
                    let ty = self.later(env, ty);
                    self.conv(depth, ty, x, y)
                };
                env = self.bind(env, x);
                ok
            })
    }

    pub fn will_make(&mut self, how: How<'h>) -> Ty {
        self.conv.types_to_make.push((how, Val::NONE));
        Ty(self.conv.types_to_make.len() as u32 - 1)
    }

    /// The head form of the type.
    pub fn made(&mut self, ty: Ty) -> Val {
        // (terms may be asked of at no type)
        let Some(&(how, known)) = self.conv.types_to_make.get(ty.0 as usize) else {
            return Val::NONE;
        };
        if known != Val::NONE {
            return self.force(known);
        }
        let v = self.folded(how);
        let v = self.force(v);
        self.conv.types_to_make[ty.0 as usize].1 = v;
        v
    }

    /// The same if a few unfoldings give it; else a type that waits.
    pub fn glance(&mut self, ty: Ty) -> Val {
        let (how, known) = self.conv.types_to_make[ty.0 as usize];
        if known != Val::NONE {
            return self.peek(known);
        }
        let v = self.folded(how);
        let v = self.cheaply(v);
        if !v.waits() {
            self.conv.types_to_make[ty.0 as usize].1 = v;
        }
        v
    }

    /// The head form of a type, if it is cheap.
    fn cheaply(&mut self, ty: Val) -> Val {
        let ty = self.peek(ty);
        if !ty.waits() || self.cell(ty) == Val::NONE && self.conv.units.get(ty, ty).is_some() {
            return ty;
        }
        self.trial(GLANCE, |m| m.force(ty)).unwrap_or_else(|| {
            self.conv.units.put(ty, ty, Val::BOT);
            ty
        })
    }

    pub fn a_few_steps(&mut self, mut v: Val) -> Val {
        for _ in 0..16 {
            v = match self.head_call(v) {
                (Some(_), _) => self.step(v),
                _ => break,
            };
            v = self.open(v);
        }
        v
    }

    fn folded(&mut self, how: How<'h>) -> Val {
        self.meter.probe();
        let v = match how {
            How::Given(v) => v,
            How::Arg(f, k) => {
                let (ty, args) = self.function(f);
                self.along(ty, args.to(k as usize), true)
            }
            How::Entry(of, which, k, entries) => {
                let of = self.made(of);
                let of = self.force(of);
                if of == Val::NONE || of.neutral() {
                    return of;
                }
                self.entry_type(of, which, k as usize, |_, j| entries.get(j))
            }
            How::Place(a, b, level) => {
                let [x, y] = [a, b].map(|v| self.at_level(self.place_of(v), level));
                match [x, y]
                    .map(|v| self.open(v))
                    .into_iter()
                    .find(|v| v.neutral())
                {
                    Some(neutral) => self.type_of(neutral),
                    None => self.type_of_place(a, level),
                }
            }
            How::Cod(pi, xs) => {
                let pi = self.made(pi);
                self.along(pi, xs, false)
            }
        };
        self.open(v)
    }

    fn next(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> Step {
        let ty = self.will_make(how);
        judge(cx, ty, a, b)
    }

    fn wait(&mut self, it: Judgment, then: Then) {
        if self.conv.goals.len().max(self.conv.types_to_make.len()) >= MOST {
            limit(Limit::Rows)
        }
        if self.conv.goals.len() % (1 << 16) == (1 << 16) - 1 {
            self.weigh();
        }
        let (work, judged, from) = (self.meter.spent(), self.conv.judged, self.conv.marks());
        self.conv.goals.push(Goal {
            failed: false,
            it,
            then,
            work,
            judged,
            from,
        });
    }

    fn waits(&mut self, how: Wait) -> Step {
        self.conv.wait = how;
        Done(false)
    }

    /// The pair waits for what was met since, in the place of what was parked since.
    fn park(&mut self, j: Judgment, from: Marks) {
        let ty = match j.ty {
            SORT => Val::NONE,
            _ => match self.conv.types_to_make[j.ty.0 as usize] {
                (how, Val::NONE) => self.folded(how),
                (_, known) => known,
            },
        };
        // (where a blank hides the type, what stands around it is parked)
        if ty == Val::NONE && j.ty != SORT {
            return self.conv.wait = Wait::Whole;
        }
        let conv = &mut self.conv;
        let (depth, why, rest) = (j.cx.depth, conv.why, std::mem::take(&mut conv.rest));
        let pair = Pair {
            depth,
            ty,
            a: j.a,
            b: if rest[..2] == [j.a, j.b] {
                rest[2]
            } else {
                j.b
            },
            why,
        };
        conv.parked.truncate(from.parked as usize);
        conv.parked.push((pair, from.met, conv.met.len() as u32));
        conv.wait = Wait::Parts;
    }

    fn must_wait(&mut self, j: Judgment, from: Marks, why: u8) -> Step {
        if !self.implied() {
            return Done(false);
        }
        (self.conv.why, self.conv.wait) = (why, Wait::Whole);
        if !j.cx.stops {
            self.park(j, from);
        }
        Done(false)
    }

    /// Names all on which it turns whether a pair waits.
    fn now(&mut self, cx: Cx) -> Val {
        let [blanks, levels] = self.frozen_below();
        self.mk_tuple([self.moves(), blanks, levels, cx.stage].map(|n| Val::nat(n.into())))
    }

    /// Work with a bound of its own, which is not taken from the share of the comparison in hand.
    pub fn within_its_own<T>(
        &mut self,
        units: u64,
        work: impl FnOnce(&mut Self) -> T,
    ) -> Option<T> {
        let (until, before) = (
            std::mem::replace(&mut self.conv.walk.1, u64::MAX),
            self.meter.spent(),
        );
        let it = self.within(units, work);
        self.conv.walk.1 = until.saturating_add(self.meter.spent() - before);
        it
    }

    /// The parts of two types, through records and function types, that name no earlier part and are stuck on both sides.
    pub fn stuck_parts(&mut self, whole: Judgment, found: &mut Vec<Judgment>) {
        let mut todo = vec![whole];
        while let Some(j) = todo.pop() {
            if self.open_in(j.a).max(self.open_in(j.b)) != Open::Terms {
                continue;
            }
            let (mut cx, [a, b], from) = (j.cx, j.met.map(|v| self.force(v)), todo.len());
            let mut part = |cx, a, b| todo.push(judgment(cx, SORT, a, b));
            match [a, b].map(|v| self.kind_of(v)) {
                [Some(Kind::RecTy), Some(Kind::RecTy)] if self.labels(a) == self.labels(b) => {
                    let (mut earlier, mut places) = (Vec::new(), Vec::new());
                    for (k, &field) in self.tele(b, FIELDS).iter().enumerate() {
                        let p = self.entry_type(a, FIELDS, k, |_, j| earlier[j]);
                        if !self.names_one(field, (0, k), &places) {
                            part(cx, p, self.entry_type(b, FIELDS, k, |_, j| earlier[j]));
                        }
                        earlier.push(self.bound(&mut cx, p));
                        places.push(k);
                    }
                }
                [Some(Kind::Pi), Some(Kind::Pi)] => {
                    let [Some(_), Some((_, cod))] = [a, b].map(|v| self.plain_pi(self.text_in(v)))
                    else {
                        continue;
                    };
                    let dom = self.pi_dom(a);
                    part(cx, dom, self.pi_dom(b));
                    if !self.names_one(cod, (0, 1), &[0]) {
                        let x = self.bound(&mut cx, dom);
                        part(cx, self.pi_cod(a, x), self.pi_cod(b, x));
                    }
                }
                _ if a.stuck() && b.stuck() => found.push(Judgment { a, b, ..j }),
                _ => {}
            }
            todo[from..].reverse();
        }
    }

    /// The answer in hand rests on this.
    pub fn note(&mut self, on: On) {
        self.conv.met.push(on);
    }

    /// The head form of the type at which the sides are compared; none if they are types.
    pub fn type_of_pair(&mut self, j: Judgment) -> Option<Val> {
        (j.ty != SORT).then(|| self.made(j.ty))
    }

    pub fn is_open(&self, on: On) -> bool {
        match on {
            On::Blank(b) => self.is_wanted(b),
            On::Level(p) => self.level_is_open(p),
        }
    }

    /// Before a blank is solved or waited for: does each congruence under way follow from its pair?
    fn implied(&mut self) -> bool {
        self.implied_but(None, false).is_some()
    }

    /// The same for a pair that may be solved. If its type has one element at most, any solution serves, so goals at such types
    /// are passed over; so they are for `any` pair. Gives the first of them.
    fn implied_but(&mut self, pair: Option<Judgment>, any: bool) -> Option<Option<usize>> {
        self.conv.cut.is_none().then_some(())?;
        let (mut k, mut passed) = (self.conv.read, None);
        while let Some(&Goal { it, then, .. }) = self.conv.goals.get(k) {
            if then == Then::Eta && it.ty != SORT {
                let ty = self.made(it.ty);
                let free = |m: &mut Self| {
                    let own = pair.and_then(|j| Some((j.cx, m.type_of_pair(j)?)));
                    own.is_some_and(|(cx, ty)| m.reads(cx, ty) == Reads::AtMostOne)
                };
                let cut = match self.reads(it.cx, ty) {
                    Reads::Yes => None,
                    Reads::AtMostOne if any || passed.is_some() || free(self) => {
                        passed = passed.or(Some(k));
                        None
                    }
                    Reads::One | Reads::AtMostOne => Some(Cut::Holds),
                    Reads::Open(on) => Some(Cut::Stands(on)),
                    Reads::Other => Some(Cut::Eta),
                };
                if let Some(cut) = cut {
                    self.conv.cut = Some(passed.map_or((k, cut), |first| (first, Cut::Holds)));
                    return None;
                }
            }
            k += 1;
            self.conv.read = passed.unwrap_or(k);
        }
        Some(passed)
    }

    /// Of a type whose variables have levels below `depth`.
    pub fn is_read(&mut self, depth: u32, ty: Val) -> Reads {
        self.reads(self.outermost(depth, [ty; 3]), ty)
    }

    fn reads(&mut self, mut cx: Cx, ty: Val) -> Reads {
        self.meter.probe();
        let ty = self.force(ty);
        self.deeper();
        match self.kind_of(ty) {
            None if matches!(ty.as_imm(), Some((Imm::Type, _))) => Reads::Yes,
            Some(Kind::Data) if self.has_equal_elements(ty) => Reads::AtMostOne,
            Some(Kind::Data) => Reads::Yes,
            _ if ty.stuck() => match self.blocker(ty) {
                Some(b) => Reads::Open(b),
                None => Reads::Yes,
            },
            Some(Kind::Sub) if self.part(ty, 1) == Val::TOP => Reads::One,
            Some(Kind::Sub) => self.reads(cx, self.part(ty, 0)),
            Some(Kind::RecTy | Kind::Record) => {
                let way = self.way_at(ty);
                if let Some(known) = self.conv.reading.recall(ty, way) {
                    return match known {
                        Val::TOP => Reads::Yes,
                        Val::BOT => Reads::One,
                        _ => Reads::AtMostOne,
                    };
                }
                let now = u64::from(self.moves()) << 1 | u64::from(way != ty);
                let now = Val::nat(now);
                if let Some(known) = self.conv.reading.recall(ty, now) {
                    let on = (known.0 >> 1).checked_sub(1);
                    return on.map_or(Reads::Other, |b| Reads::Open(BlankId(b as u32)));
                }
                let (mut earlier, mut all) = (Vec::new(), Reads::One);
                for k in 0..self.tele(ty, FIELDS).len() {
                    let field = self.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                    earlier.push(self.bound(&mut cx, field));
                    match self.reads(cx, field) {
                        Reads::One => {}
                        Reads::AtMostOne if all != Reads::One => {}
                        Reads::Other if matches!(all, Reads::Open(_)) => {}
                        it => all = it,
                    }
                    if all == Reads::Yes {
                        break;
                    }
                }
                match all {
                    Reads::Yes => self.conv.reading.put(ty, way, Val::TOP),
                    Reads::One => self.conv.reading.put(ty, way, Val::BOT),
                    Reads::AtMostOne => self.conv.reading.put(ty, way, Val::STAR),
                    Reads::Other => self.conv.reading.put(ty, now, Val::nat(0)),
                    Reads::Open(b) => self.conv.reading.put(ty, now, Val::nat(u64::from(b.0) + 1)),
                }
                all
            }
            Some(Kind::Ext) => {
                let dims = self.bound_dims(&mut cx, ty);
                let faces = self.boundary(ty, dims);
                if Self::live(faces).is_some() {
                    return Reads::One;
                }
                let family = self.family(ty, dims);
                self.reads(cx, family)
            }
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                    let mut clauses = self.clauses(self.part(dom, 0));
                    let each = |all, s| {
                        let there = self.subst(ty, s);
                        let cod = self.pi_cod(there, Val::STAR);
                        match self.reads(cx, cod) {
                            Reads::One => Some(all),
                            it => (it == Reads::AtMostOne).then_some(it),
                        }
                    };
                    return clauses.try_fold(Reads::One, each).unwrap_or(Reads::Other);
                }
                let x = self.bound(&mut cx, dom);
                let cod = self.pi_cod(ty, x);
                self.reads(cx, cod)
            }
            _ => Reads::Other,
        }
    }

    /// A no, for good or until the next solution.
    fn refuted(&mut self, j: Judgment, from: Marks) -> Option<Val> {
        let spelled = self.reads_empty_types && self.conv.passed_empty;
        let flex = Val::nat(u64::from(j.cx.flex) | u64::from(spelled) << 1);
        let met = from.met as usize;
        if self.conv.met.len() == met {
            return Some(flex);
        }
        let front = [flex, Val::nat(self.moves().into())];
        let on = self.conv.met_since(from);
        j.cx.dry.then(|| self.mk_tuple(front.into_iter().chain(on)))
    }

    fn still_refuted(&mut self, cx: Cx, known: Option<Val>) -> bool {
        // (bit 0: by an attempt; bit 1: by spelling)
        let way = u64::from(cx.flex) | u64::from(self.reads_empty_types) << 1;
        let holds = |it: Val| it.as_nat().is_some_and(|it| it & !way == 0);
        let Some(open) = known.filter(|it| it.tag() != Tag::Nat) else {
            return known.is_some_and(holds);
        };
        let open = self.parts(open);
        let still = cx.dry && holds(open.get(0)) && open.get(1) == Val::nat(self.moves().into());
        if still {
            self.conv.met.extend(open.from(2).iter().map(On::of));
        }
        still
    }

    /// The type that the entry at this level has where a blank's value stands.
    pub fn type_of_place(&mut self, blank: Val, level: u32) -> Val {
        let (own, at) = (self.row(BlankId(self.aux(blank))).cx, self.place_of(blank));
        let (outer, ty) = (self.outer(own, level), self.type_at(own, level));
        let ty = self.folded_reading(&Ren::bare(outer), ty, Val::NONE);
        let list = self.cut(at.list, level);
        self.eval_in(Scope { list, ..at }, ty)
    }

    /// One solution at two places, or one function that keeps its type at two lists of arguments, which are soon seen to be equal.
    fn one_instance(&mut self, depth: u32, [a, b]: [Val; 2]) -> bool {
        let equal = |m: &mut Self, ty: &dyn Fn(&mut Self) -> Val, x, y| {
            x == y || {
                let ty = ty(m);
                m.conv(depth as usize, ty, x, y)
            }
        };
        if let (Some((f, xs)), Some((g, ys))) = (self.as_applied(a), self.as_applied(b)) {
            let each = |m: &mut Self, k| {
                let dom = |m: &mut Self| m.along(m.part(f, 1), xs.to(k), true);
                equal(m, &dom, xs.get(k), ys.get(k))
            };
            return (f, xs.len()) == (g, ys.len())
                && self.within(GLANCE, |m| (0..xs.len()).all(|k| each(m, k))) == Some(true);
        }
        let (Some((id, x)), Some((other, y))) = (self.away(a), self.away(b)) else {
            return false;
        };
        (id, x.lv) == (other, y.lv) && {
            let (named, own) = (self.may_name(id), self.row(id).cx);
            let from = self.count(self.common(x.list, y.list));
            let [xs, ys] = [x, y].map(|it| self.placed(id, it.list, from));
            let mut passed = Vec::new();
            let mut each = |m: &mut Self, ((l, x), (_, y)): ((u32, Val), (u32, Val))| {
                if x == y || !named(l) {
                    passed.extend((x != y).then_some(l as usize));
                    return true;
                }
                let rests = |m: &mut Self| {
                    let (outer, ty) = (m.outer(own, l), m.type_at(own, l));
                    let ty = m.folded_reading(&crate::read::Ren::bare(outer), ty, Val::NONE);
                    m.names_one(ty, (0, l as usize), &passed)
                };
                m.entry_at(own, l) == Entry::Var
                    && (passed.is_empty() || !rests(m))
                    && equal(m, &|m| m.type_of_place(a, l), x, y)
            };
            self.within(GLANCE, |m| xs.into_iter().zip(ys).all(|it| each(m, it))) == Some(true)
        }
    }

    /// Equal as they stand, or an open blank stands in them.
    pub(crate) fn levels_may_meet(&mut self, x: Levels, y: Levels) -> bool {
        let both = self.terms.levels(x).iter().zip(self.terms.levels(y));
        x == y
            || both.into_iter().all(|(&l, &m)| {
                let (l, m) = (self.solved_level(l), self.solved_level(m));
                l == m || self.terms.level_scope(l).max(self.terms.level_scope(m)) > FIRST_BLANK
            })
    }

    /// Whether a text under the places from `base` to `at` names one of `places`, which ascend: those that have not held. A place
    /// whose type names one is not compared, and so has not held either.
    fn names_one(&mut self, t: Tm, (base, at): (usize, usize), places: &[usize]) -> bool {
        if places.is_empty() {
            return false;
        }
        let is = |x: u32| {
            (x as usize) < at - base && places.binary_search(&(at - 1 - x as usize)).is_ok()
        };
        if self.terms.hole(t) {
            let depth = self.terms.loose(t);
            return (self.levels_named(t, depth, true).into_iter()).any(|l| is(depth - 1 - l));
        }
        let mut free = self
            .free(t, false)
            .take_while(|&x| (x as usize) < at - base);
        free.any(|x| is(x) && self.terms.mentions(t, x, x + 1))
    }

    /// The same of the domain at argument k of an application or a constant. `rest`: how far its type's text was read.
    fn domain_names(
        &mut self,
        f: Val,
        k: usize,
        places: &[usize],
        rest: &mut ((usize, usize), Tm),
    ) -> bool {
        loop {
            let ((base, at), t) = *rest;
            match (t != Tm(0)).then(|| self.terms.node(t)) {
                Some(Node::Pi(dom, _)) if at == k => {
                    return self.names_one(dom, (base, at), places);
                }
                Some(Node::Pi(_, cod)) => *rest = ((base, at + 1), cod),
                Some(_) if self.names_one(t, (base, at), places) => return true,
                _ => {
                    let (ty, args) = self.function(f);
                    let ty = self.along(ty, args.to(at), false);
                    let ty = self.force(ty);
                    if ty.tag() != Tag::Pi {
                        return true;
                    }
                    *rest = ((at, at), self.text_in(ty));
                }
            }
        }
    }

    /// Of a reference at arguments.
    #[track_caller]
    pub fn is_operation(&mut self, call: Val) -> bool {
        self.assert_kind(call, |it| matches!(it, Kind::Rigid | Kind::Call | Kind::Op));
        self.def_row(DefId(self.aux(call))).op != 0
    }

    fn held_at_its_type(&mut self, j: Judgment) -> bool {
        let ty = self.made(j.ty);
        let typed = self.mk_tuple([j.b, ty]);
        self.conv.typed.recall(j.a, typed).is_some()
    }

    fn known_equal(&self, a: Val, b: Val) -> Option<Val> {
        let known = self.conv.yes.recall(a, b)?;
        (known.0 & EMPTY == 0 || !self.reads_empty_types).then_some(Val(known.0 & !EMPTY))
    }

    /// The mark of a yes that is found now.
    fn empty(&self) -> u64 {
        u64::from(self.conv.passed_empty && !self.reads_empty_types) * EMPTY
    }

    fn recall(&mut self, j: Judgment) -> Option<bool> {
        let known = (self.known_equal(j.a, j.b)).filter(|it| j.cx.dry || it.0 & PASSED == 0);
        self.conv.passed += u32::from(known.is_some_and(|it| it.0 & PASSED != 0));
        match known.map(|it| Val(it.0 & !PASSED)) {
            Some(UNTYPED) => Some(true),
            Some(_) if j.ty != SORT && self.held_at_its_type(j) => Some(true),
            _ => (self.still_refuted(j.cx, self.conv.no.recall(j.a, j.b))).then_some(false),
        }
    }

    /// The two are equal, at this type if that was read. `long`: they are found again when they are made again.
    fn remember(&mut self, [ty, a, b]: [Val; 3], long: bool, passed: u64) {
        if long {
            [a, b].into_iter().for_each(|v| self.keep_whole(v, &mut 64));
        }
        let typed = ty != Val::NONE && !a.neutral() && !b.neutral();
        if typed {
            let typed = self.mk_tuple([b, ty]);
            self.conv.typed.put(a, typed, Val::NONE);
        }
        self.conv
            .yes
            .put(a, b, Val(Val::nat(typed.into()).0 | passed));
    }

    /// Notes the first goals from this one on, as far as each follows from those before it, with the types that count.
    fn note_what_follows(&mut self, first: usize) {
        for k in first..self.conv.goals.len().min(first + FRONT) {
            let Goal { it, then, .. } = self.conv.goals[k];
            let typed = !it.types() && (then == Then::Eta || !it.a.neutral() && !it.b.neutral());
            let ty = if typed { self.glance(it.ty) } else { Val::NONE };
            if it.cx.dry || typed && (ty == Val::NONE || ty.waits()) {
                return;
            }
            self.conv.follows.push([ty, it.a, it.b]);
            if typed && then == Then::Eta && self.reads(it.cx, ty) != Reads::Yes {
                return;
            }
        }
    }

    /// The kernel has found them equal.
    pub fn was_judged(&mut self, [ty, a, b]: [Val; 3]) {
        self.conv.passed_empty = true;
        let met = |m: &mut Self| [ty.some().map_or(ty, |ty| m.force(ty)), m.open(a), m.open(b)];
        if let Some(met) = self.within(GLANCE, met) {
            self.remember(met, true, EMPTY);
        }
    }

    /// The value is found again when it is made again, as far as so many objects.
    fn keep_whole(&mut self, v: Val, room: &mut u32) {
        self.meter.probe();
        if matches!(
            v.tag(),
            Tag::Con | Tag::Data | Tag::Ne | Tag::Call | Tag::Cell
        ) && *room > 0
        {
            *room -= 1;
            self.keep(v);
            self.parts(v)
                .iter()
                .for_each(|part| self.keep_whole(part, room));
        }
    }

    /// What a frame eliminates.
    pub fn below(&mut self, frame: Val) -> Val {
        self.open(self.part(frame, 0))
    }

    /// One head under the same kinds of frame. The head may be what an eliminator is about to take apart. Beneath eliminators
    /// of empty types any heads do.
    pub fn alike(&mut self, mut a: Val, mut b: Val) -> bool {
        while a != b {
            if !a.neutral() || !b.neutral() {
                return !a.neutral() && !b.neutral();
            }
            let (kind, levels) = (self.kind(a), |m: &Self, v| Lenv::of(m.part(v, 0)).levels());
            match kind {
                Kind::Cap | Kind::StuckHCom | Kind::HCom if kind != self.kind(b) => return false,
                Kind::Cap => {}
                Kind::StuckHCom | Kind::HCom => return true,
                _ if self.header(a) != self.header(b) => return false,
                Kind::Rigid | Kind::Call | Kind::Op => {
                    return self.levels_may_meet(levels(self, a), levels(self, b));
                }
                _ if !is_frame(kind) || self.take_nothing([a, b]) => return true,
                _ => {}
            }
            self.tick();
            (a, b) = (self.below(a), self.below(b));
        }
        true
    }

    /// Of a value that waits: the definition at its head, if it is one, and whether an eliminator or a projection waits.
    pub fn head_call(&mut self, mut v: Val) -> (Option<DefId>, bool) {
        let mut elim = false;
        while v.tag() == Tag::Flex {
            self.tick();
            elim |= matches!(self.kind(v), Kind::Elim | Kind::Proj);
            v = self.below(v);
        }
        ((v.tag() == Tag::Call).then(|| DefId(self.aux(v))), elim)
    }

    /// At a stop, notes the outermost two calls, or fields of calls, that are being compared; a pair inside an attempt only if there is
    /// no other. Two types at the root are the comparison itself, and are passed over.
    pub(crate) fn note_the_unfinished(&mut self) {
        let spent = self.meter.spent();
        if !self.meter.ran_out_under(self.conv.listens) || self.conv.unfinished.0 == spent {
            return;
        }
        let (conv, mut all) = (&self.conv, Vec::new());
        let mut roads = conv.roads.iter().peekable();
        for (k, goal) in conv.goals.iter().enumerate() {
            all.extend(std::iter::from_fn(|| roads.next_if(|it| it.0 <= k)).map(|it| it.1));
            all.push(*goal);
        }
        all.extend(roads.map(|it| it.1));
        let root = all.first().is_some_and(|it| it.it.types());
        let plain = |v| matches!(self.kind_of(v), Some(Kind::Call | Kind::Proj));
        let all = all[usize::from(root)..].iter();
        let all = all.filter(|it| it.failed && plain(it.it.a) && plain(it.it.b));
        let found = all.min_by_key(|it| it.it.cx.flex).map(|it| Unfinished {
            depth: it.it.cx.depth,
            calls: [it.it.a, it.it.b],
        });
        self.conv.unfinished = (spent, found);
    }

    /// Of the last stop at the limit.
    pub fn unfinished(&self) -> Option<Unfinished> {
        let (at, found) = self.conv.unfinished;
        found.filter(|_| at == self.meter.spent())
    }

    /// `within`, with what stood unfinished if the allowance ran out.
    pub fn within_or_unfinished<T>(
        &mut self,
        units: u64,
        work: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, Option<Unfinished>> {
        let outer = std::mem::replace(&mut self.conv.listens, self.meter.allowances() + 1);
        let done = self.within(units, work);
        self.conv.listens = outer;
        done.ok_or_else(|| self.conv.unfinished.1.take())
    }

    /// Two calls in `first` whose comparison does not end in a trial of so many steps. If all end, the two types are compared further.
    /// All this takes two trials at most, and a trial is whole or is not begun.
    pub fn never_finished(
        &mut self,
        first: Unfinished,
        (depth, [a, b]): (u32, [Val; 2]),
        steps: u64,
    ) -> Option<Unfinished> {
        let trial = steps * crate::limit::A_STEP;
        let (mut next, last) = (Some(first), self.meter.spent() + trial);
        let mut seen = crate::hash::Set::default();
        self.within(2 * trial, |m| {
            while m.meter.spent() <= last {
                let among = |it| m.long_among(it, [trial, last], &mut seen);
                if let found @ Some(_) = next.and_then(among) {
                    return found;
                }
                let further = |m: &mut Self| m.conv_ty(depth as usize, a, b);
                next = m.within_or_unfinished(trial / 8, further).err()?;
            }
            None
        })?
    }

    /// Pairs of their arguments come first.
    fn long_among(
        &mut self,
        mut it: Unfinished,
        [trial, last]: [u64; 2],
        seen: &mut crate::hash::Set<[Val; 2]>,
    ) -> Option<Unfinished> {
        self.meter.probe();
        self.tick();
        (self.meter.spent() <= last && seen.insert(it.calls)).then_some(())?;
        while (it.calls.iter()).all(|&v| v.waits() && self.kind(v) == Kind::Proj) {
            it.calls = it.calls.map(|v| self.step(v));
        }
        let [a, b] = it.calls;
        let alike = [a.tag(), b.tag()] == [Tag::Call; 2] && self.header(a) == self.header(b);
        (alike && a != b).then_some(())?;
        let [xs, ys] = it.calls.map(|v| self.parts(v).from(1));
        for (x, y) in xs.iter().zip(ys.iter()) {
            let calls = [x, y].map(|v| self.open(v));
            let it = Unfinished { calls, ..it };
            if let found @ Some(_) = self.long_among(it, [trial, last], seen) {
                return found;
            }
        }
        (self.meter.spent() <= last).then_some(())?;
        let tried = self.within(trial, |m| {
            let ty = m.type_of(a);
            m.conv(it.depth as usize, ty, a, b)
        });
        tried.is_none().then_some(it)
    }

    /// The greater unfolds first.
    pub fn precedence(&mut self, d: DefId, e: DefId) -> Ordering {
        if d == e {
            return Ordering::Equal;
        }
        self.rank(d).cmp(&self.rank(e))
    }

    /// The head form of a type.
    #[inline]
    pub fn former(&mut self, ty: Val) -> Val {
        self.force(ty)
    }

    pub fn rank(&mut self, d: DefId) -> (u128, u32, DefId) {
        (self.rank_of(d), self.outer_id(d.0).1, d)
    }

    /// Of two sides that are alike: the outermost application of a field on the left, and the two fields, if they differ.
    fn applied_fields(&mut self, j: Judgment) -> Option<(Val, Val, Val)> {
        let (mut a, mut b) = (j.a, j.b);
        while a.tag() == Tag::Flex && a != b {
            self.tick();
            let (f, g) = (self.below(a), self.below(b));
            if self.kind(a) == Kind::App && self.kind(f) == Kind::Proj {
                return (f != g).then_some((a, f, g));
            }
            (a, b) = (f, g);
        }
        None
    }

    pub fn is_introduction(&self, v: Val) -> bool {
        matches!(v.tag(), Tag::Lam | Tag::Rec)
            || matches!(
                self.kind_of(v),
                Some(Kind::ExtLam | Kind::InS | Kind::VIn | Kind::Box)
            )
    }

    /// Both sides go to their head forms, if that is due and cheap enough: the longer they have been unfolded side by
    /// side, the more it may cost, and the longer the next trial waits.
    fn try_heads(&mut self, j: &mut Judgment) -> bool {
        let (from, least) = self.conv.trials;
        let worth = TRIAL
            .saturating_mul(u64::from(1 + j.layers).pow(2))
            .max(least)
            .min(self.until(j.cx).saturating_sub(self.meter.spent()));
        let due = j.layers >= j.wait && self.meter.spent() >= from;
        let (a, b, solves) = (j.a, j.b, !j.cx.dry);
        // (a side that comes to a blank takes the other as it stands)
        let heads = |m: &mut Self| {
            let [first, second] = if b.meta() { [b, a] } else { [a, b] };
            let first = m.force(first);
            let second = if solves && m.blocker(first).is_some() {
                second
            } else {
                m.force(second)
            };
            if b.meta() {
                [second, first]
            } else {
                [first, second]
            }
        };
        let deep = self.deep();
        let trial = |m: &mut Self| m.shallow_trial((worth, deep), heads).ok();
        match due.then(|| trial(self)).flatten() {
            Some(forms) => {
                [j.a, j.b] = forms;
                return true;
            }
            None if due => {
                j.wait = 2 * j.layers + 1;
                self.conv.trials = (
                    self.meter.spent().saturating_add(worth),
                    worth.saturating_mul(2),
                );
            }
            None => {}
        }
        !j.a.waits() && !j.b.waits()
    }

    /// An elimination or operation, with an application at most, in which a blank has stood.
    fn goes_on(&mut self, mut v: Val) -> bool {
        if v.stale() && self.kind(v) == Kind::App {
            v = self.part(v, 0);
        }
        v.stale()
            && (self.kind(v) == Kind::Elim || self.kind(v) == Kind::Rigid && self.is_operation(v))
    }

    /// Nothing is open in it; such an elimination is not run to see that.
    fn is_closed(&mut self, v: Val) -> bool {
        let (mut work, mut seen) = (vec![v], crate::hash::Set::default());
        while let Some(v) = work.pop() {
            self.tick();
            match self.goes_on(v) {
                true => work.extend(self.parts(v).iter().filter(|&it| seen.insert(it))),
                false if self.open_in(v) == Open::Nothing => {}
                false => return false,
            }
        }
        true
    }

    /// How deep a step of the comparison in hand may nest before that counts as long.
    fn deep(&self) -> u32 {
        if self.conv.walk.1 == u64::MAX {
            u32::MAX
        } else {
            DEEP
        }
    }

    /// The work at which the attempt in hand is given up, or the comparison put off.
    fn until(&self, cx: Cx) -> u64 {
        let attempt = if cx.flex {
            self.conv.attempt.1
        } else {
            u64::MAX
        };
        attempt.min(self.conv.walk.1)
    }

    /// Steps while the head ranks above `floor`. A frame is made again only when what it eliminates has come to rest.
    pub fn descend(&mut self, start: Val, floor: DefId) -> Val {
        self.meter.probe();
        let key = Val::nat(floor.0.into());
        let (mut v, work) = (start, self.meter.spent());
        while v.waits()
            && !(v.tag() == Tag::Call && self.precedence(DefId(self.aux(v)), floor).is_le())
        {
            self.tick();
            if let Some(known) = self.conv.landed.recall(v, key) {
                v = known;
                break;
            }
            let on = if v.tag() == Tag::Flex {
                self.below(v)
            } else {
                Val::NONE
            };
            if !on.waits() {
                v = self.step(v);
                continue;
            }
            let rested = self.descend(on, floor);
            if rested != on {
                v = self.replay(v, rested);
            }
            if rested.waits() {
                break;
            }
        }
        if self.meter.spent() - work >= WORTH[0] {
            self.conv.landed.put(start, key, v);
        }
        v
    }

    /// Before anything is computed for congruence's sake: does a goal hold by its type alone?
    fn look_back(&mut self) -> bool {
        while let Some(&Goal { it, then, .. }) = self.conv.goals.get(self.conv.looked) {
            if !matches!(then, Then::Nothing | Then::Fold) && !it.looked && it.ty != SORT {
                let ty = self.glance(it.ty);
                let solves = it.cx.flex || !it.cx.dry;
                if self.has_one_element(it.cx, ty, &mut { FORMERS })
                    && !(solves && self.leaves(it, ty))
                {
                    self.conv.cut = Some((self.conv.looked, Cut::Holds));
                    self.by_its_type(it);
                    return true;
                }
            }
            self.conv.looked += 1;
        }
        false
    }

    /// To hold by the type alone would leave a blank with nothing to take, since η gives no element here.
    fn leaves(&mut self, j: Judgment, ty: Val) -> bool {
        self.conv.passed_empty
            && !self.reads_empty_types
            && self.open_in(j.a).max(self.open_in(j.b)) == Open::Terms
            && self.reads(j.cx, ty) == Reads::AtMostOne
    }

    /// `by_its_type`, but that an attempt which would do so is given up.
    fn by_this_type(&mut self, j: Judgment, ty: Val) -> Step {
        if !(j.cx.flex && self.leaves(j, ty)) {
            return self.by_its_type(j);
        }
        let mut open = Vec::new();
        for v in [j.a, j.b] {
            self.every_open(v, &mut Default::default(), &mut open);
        }
        (self.conv.met).extend(open.into_iter().flatten().map(On::Blank));
        Done(false)
    }

    /// It holds by its type alone. A blank that is passed over so is counted.
    fn by_its_type(&mut self, j: Judgment) -> Step {
        let open = j.cx.dry && self.open_in(j.a).max(self.open_in(j.b)) == Open::Terms;
        self.conv.passed += u32::from(open);
        Done(true)
    }

    /// Of a data type in head form, by the rules that are in force.
    fn has_equal_elements(&mut self, ty: Val) -> bool {
        self.is_an_empty_type(ty) && !self.reads_empty_types
    }

    /// The second key of what is kept of a type.
    fn way_at(&self, ty: Val) -> Val {
        if self.reads_empty_types {
            Val::STAR
        } else {
            ty
        }
    }

    /// Does η alone make any two elements of this type equal? No claims nothing.
    fn has_one_element(&mut self, mut cx: Cx, ty: Val, formers: &mut u32) -> bool {
        self.meter.probe();
        *formers = formers.saturating_sub(1);
        match self.kind_of(ty) {
            _ if *formers == 0 => false,
            Some(Kind::Sub) => self.part(ty, 1) == Val::TOP,
            Some(Kind::Data) => self.has_equal_elements(ty),
            Some(Kind::RecTy | Kind::Record) => {
                let way = self.way_at(ty);
                if let Some(known) = self.conv.units.recall(ty, way) {
                    return known == Val::TOP;
                }
                let mut earlier = Vec::new();
                let one = (0..self.tele(ty, FIELDS).len()).all(|k| {
                    let field = self.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                    earlier.push(self.bound(&mut cx, field));
                    let field = self.cheaply(field);
                    self.has_one_element(cx, field, formers)
                });
                // (a solution may leave a field one element)
                if *formers > 0 && !ty.meta() || one {
                    self.conv
                        .units
                        .put(ty, way, if one { Val::TOP } else { Val::BOT });
                }
                one
            }
            Some(Kind::Ext) => {
                let dims = self.bound_dims(&mut cx, ty);
                let faces = self.boundary(ty, dims);
                Self::live(faces).is_some() || {
                    let family = self.family(ty, dims);
                    let family = self.cheaply(family);
                    self.has_one_element(cx, family, formers)
                }
            }
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                    self.clauses(self.part(dom, 0)).len() == 0
                } else {
                    let x = self.bound(&mut cx, dom);
                    let cod = self.pi_cod(ty, x);
                    let cod = self.cheaply(cod);
                    self.has_one_element(cx, cod, formers)
                }
            }
            _ => false,
        }
    }

    /// It has no constructor and no index, so that any two elements are equal.
    pub fn is_empty(&mut self, d: u32) -> bool {
        let data = self.data(DataId(d));
        let is = data.cons.is_empty() && data.derived.get().is_some_and(|it| it.plain);
        self.conv.passed_empty |= is;
        is
    }

    /// The same of a data type in head form.
    pub fn is_an_empty_type(&mut self, ty: Val) -> bool {
        self.is_empty(self.aux(ty))
    }

    pub fn has_met_an_empty_type(&self) -> bool {
        self.conv.passed_empty
    }

    /// What `ask` gives if two elements of an empty type are told apart: for asking whether a term can be written without a variable.
    pub fn by_spelling<T>(&mut self, ask: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.reads_empty_types, true);
        let it = ask(self);
        self.reads_empty_types = outer;
        it
    }

    /// Each frame takes apart an element of an empty type, not always the same one.
    pub fn take_nothing(&mut self, both: [Val; 2]) -> bool {
        let they_do = both.into_iter().all(|v| {
            self.kind_of(v) == Some(Kind::Elim) && {
                let cases = self.part(v, 1);
                let d = match self.kind(cases) {
                    Kind::Cases => match self.terms.node(self.terms.head_of(self.text_in(cases))) {
                        Node::Elim(d, ..) => d.0,
                        _ => unreachable!("cases"),
                    },
                    _ => {
                        self.assert_kind(cases, |it| it == Kind::ElimPart);
                        self.aux(cases)
                    }
                };
                self.is_empty(d)
            }
        });
        they_do && !self.reads_empty_types
    }

    /// The same, beneath frames of one kind.
    pub fn come_to_nothing(&mut self, [mut a, mut b]: [Val; 2]) -> bool {
        while self.is_frame(a) && self.is_frame(b) && self.header(a) == self.header(b) {
            if self.take_nothing([a, b]) {
                return true;
            }
            (a, b) = (self.below(a), self.below(b));
        }
        false
    }

    /// A fresh variable of this type, 𝕀 or 𝔽.
    pub fn bound(&mut self, cx: &mut Cx, ty: Val) -> Val {
        if ty != Val::INTERVAL && ty != Val::COF_SORT {
            cx.depth += 1;
            return self.var_of(cx.depth as usize - 1, ty, cx.opens);
        }
        // (what may be read back goes by levels)
        if u64::from(cx.used) & META != 0 {
            cx.depth += 1;
            let atom = self.opened_at(cx.opens, cx.depth - 1);
            return self.variable(atom, ty).1;
        }
        // (past the few that have a bit, by the depth, so that comparisons side by side meet the same variables)
        let x = match (cx.used >> 6).trailing_ones() {
            free @ ..EXACT => free,
            _ => (1 << 30) + cx.depth,
        };
        cx.depth += 1;
        cx.used |= atom_bit(x) as u32;
        if ty == Val::INTERVAL {
            Val::dim(x)
        } else {
            Val::imm(Imm::CofVar, x)
