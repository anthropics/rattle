// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far a call is unfolded before a walk looks at its parts (s4 §4.13). Every stage of its computation is the same value: a `Reading` picks
//! the stage, and `Shown` holds it. `course` follows a value from call to call, `matches` and `left` ask about a function's own match,
//! and `made` tells an author's definitions from generated ones.

mod course;
mod left;
mod made;
mod matches;

pub use made::Made;

use crate::Tc;
use crate::matcher::Frame;
use antt_values::value::ATOMS;
use antt_values::{DefId, Held, Kind, Map, Node, Set, Tag, Tm, Val, View};
use course::Course;
use made::Names;
use std::rc::Rc;

/// Once a call has taken more steps than this to read, the calls of its definition that have one text share one reading.
const DEAR: u64 = 4096;

/// Which form of a call a walk shows.
#[derive(Clone, Copy)]
pub(crate) struct Reading<'x> {
    /// the definitions that the tactic's list names, whose calls are opened
    pub opened: &'x [DefId],
    /// only what fires is opened: a definition that just stands for something stays
    pub held: bool,
    /// a call stays only while its function's own match waits on an argument or lacks it, or while it is stuck under an elimination
    pub computed: bool,
    /// a call that fits a clause of its function reads as that clause's right side
    pub by_clauses: bool,
    /// for a round of `simp`, which is shown a stuck call under an eliminator too
    pub round: bool,
}

/// What a walk shows of a value.
#[derive(Clone)]
pub(crate) struct Shown {
    /// a head form, or a folded call with the frames that stand over it
    pub v: Val,
    /// the node of the call at the head of `v`, if that stays folded
    pub call: Option<Val>,
    /// the definitions of the text that were opened on the way to `v`, outermost first
    pub through: Rc<[DefId]>,
    /// a call was opened on the way
    pub opened: bool,
    /// with `computed` and `by_clauses`: the opened calls of the text and of `where` blocks that had nothing but arguments over them
    pub passed: Rc<[Passed]>,
    /// a reading with `computed` may show more
    pub may_hide: bool,
    /// without `computed`: the definition of the text whose call stays because it is stuck
    pub kept: Option<DefId>,
    /// without `computed`: something has fired on the way to `v`, a clause, or a call's own projection or path application
    pub fired: bool,
    /// `call` waits, under no eliminator: [`crate::walk::Here::stuck_call`] at an ordinary place
    pub stuck: bool,
    /// the number of calls on the way, by which [`Tc::shown`] charges
    calls: u64,
    /// the cases that were named on the way, to be named again when this answer is reused
    names: Rc<[(Val, Val)]>,
    /// the value whose reading has the rest of `through` and `passed`: a chain of clauses keeps each entry once
    rest: Option<Val>,
}

/// A call that was opened on the way to the form that is shown.
#[derive(Clone, Copy)]
pub(crate) struct Passed {
    pub call: Val,
    /// it was read as a clause's right side
    pub by_a_clause: bool,
    /// how many of [`Shown::through`] came before it
    pub through: usize,
}

/// What readings keep for as long as a tactic runs.
#[derive(Default)]
pub struct Ways {
    /// `Machine::moves` when the answers about values were found: they go stale when a blank is solved
    moves: u32,
    /// each [`Reading::opened`] so far, so that a key can name it by its number
    lists: Vec<Vec<DefId>>,
    /// by value and `key`: what is shown, and what a call reads as by its clause
    shown: Map<(Val, u32), Shown>,
    by_clauses: Map<(Val, u32), Option<Val>>,
    /// the definitions of which a call took more than [`DEAR`] steps to read, and the first call of each text
    dear: Set<DefId>,
    texts: Map<(Tm, Val), Val>,
    by_cases: Map<(DefId, Held), bool>,
    matches: matches::Matches,
    names: Names,
    left: left::Left,
    pub(crate) needs: crate::motive::needs::Last,
}

impl Ways {
    /// A walk begins: cases have only the names that it meets itself. What is given belongs to the walk that was under way.
    pub(crate) fn anew(&mut self) -> Names {
        std::mem::take(&mut self.names)
    }

    pub(crate) fn goes_on(&mut self, names: Names) {
        self.names = names;
    }

    /// The number under which answers for this reading are kept. Stale answers are dropped first.
    fn key(&mut self, moves: u32, how: Reading) -> u32 {
        if std::mem::replace(&mut self.moves, moves) != moves {
            self.shown.retain(|it, _| !it.0.meta());
            self.by_clauses.retain(|it, _| !it.0.meta());
            self.left.forgets();
            self.matches.forgets();
            self.texts.retain(|_, call| !call.meta());
        }
        let known = self.lists.iter().position(|it| it == how.opened);
        let list = known.unwrap_or_else(|| {
            self.lists.push(how.opened.to_vec());
            self.lists.len() - 1
        });
        let marks = [how.held, how.computed, how.by_clauses, how.round];
        (marks.into_iter()).fold(list as u32, |all, it| all << 1 | u32::from(it))
    }
}

impl Tc<'_, '_> {
    /// What the reading shows of `v`. If calls lie on the way it costs a step for each and one more, whether or not the answer was kept.
    pub(crate) fn shown(&mut self, v: Val, how: Reading) -> Shown {
        let it = self.read(v, how);
        self.ways.names.met.clear();
        self.spend(it.calls + u64::from(it.calls > 0));
        it
    }

    /// The same without that charge.
    pub(crate) fn read(&mut self, v: Val, how: Reading) -> Shown {
        self.m.meter.probe();
        let v = self.m.open(v);
        let mut it = self.read_in_part(v, how);
        let Some(mut next) = it.rest.take() else {
            return it;
        };
        let (mut through, mut passed) = (it.through.to_vec(), it.passed.to_vec());
        loop {
            let key = (next, self.ways.key(self.m.moves(), how));
            let known = self.ways.shown.get(&key).cloned();
            let rest = known.unwrap_or_else(|| self.read_in_part(next, how));
            passed.extend(rest.passed.iter().map(|it| Passed {
                through: it.through + through.len(),
                ..*it
            }));
            through.extend(&*rest.through);
            let Some(further) = rest.rest else { break };
            next = further;
        }
        (it.through, it.passed) = (through.into(), passed.into());
        (self.m).holds_beside(size_of_val(&*it.through) + size_of_val(&*it.passed));
        let key = (v, self.ways.key(self.m.moves(), how));
        self.ways.shown.insert(key, it.clone());
        it
    }

    /// The same, but for what [`Shown::rest`] has.
    fn read_in_part(&mut self, v: Val, how: Reading) -> Shown {
        self.m.meter.probe();
        let v = self.m.open(v);
        if !v.waits() {
            return self.at_rest(v, how);
        }
        let key = (v, self.ways.key(self.m.moves(), how));
        if let Some(known) = self.ways.shown.get(&key) {
            self.ways.names.learns(&known.names);
            return known.clone();
        }
        let named = self.ways.names.met.len();
        let shares = how.computed && !how.round && self.m.kind(v) == Kind::Call;
        let first = shares.then(|| self.first_of_its_text(v)).flatten();
        let mut it = match first.filter(|&it| it != v) {
            Some(first) => self.read_in_part(first, how),
            None => {
                let began = self.steps();
                let mut course = Course::from(self, v, how);
                let at = match how.computed {
                    true => course.computed(self, v, how),
                    false => course.plain(self, how),
