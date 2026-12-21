// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two turns in which `rw` seeks a stuck term: where the text has it among a call's arguments, and then in what such calls open to.

use super::Turn;
use super::term::Term;
use crate::calls::{Passed, Shown};
use crate::walk::{Is, Place, Walk};
use crate::{Res, Tc};
use antt_values::moved::{Puts, Reach};
use antt_values::{Binder, Cx, Kind, Lenv, Map, Ren, Set, Tag, Tm, Val, View};

#[derive(Default)]
pub(super) struct Turns {
    turn: Option<Turn>,
    /// In the first turn: the place lies in the arguments of a call that may stay. In the second: beneath a call that was opened.
    within: bool,
    pub by_arguments: bool,
    /// the motive's variable, and whether a value names it
    variable: Puts,
    reach: Reach,
    names: Map<Val, bool>,
    /// pairs that were found to be written alike
    alike: Set<(Val, Val)>,
}

impl Turns {
    /// `x`: the motive's variable.
    pub fn new(tc: &mut Tc, turn: Option<Turn>, x: Val) -> Turns {
        let mut variable = Puts::default();
        variable.add(tc.m, x, x);
        Turns {
            turn,
            variable,
            ..Turns::default()
        }
    }

    /// What a visit depends on beside its value, type and face.
    pub fn mark(&self) -> bool {
        self.within
    }

    pub fn reads_as_written(&self) -> bool {
        self.within && self.turn == Some(Turn::First)
    }

    /// In the second turn: a value that does not name the motive's variable holds no call that the first turn left folded.
    pub fn passes_by(&mut self, tc: &mut Tc, v: Val) -> bool {
        if self.within || self.turn != Some(Turn::Second) {
            return false;
        }
        let (variable, reach) = (&self.variable, &mut self.reach);
        let names = || tc.m.names_one_of(v, variable, reach, &mut Set::default());
        !*self.names.entry(v).or_insert_with(names)
    }
}

/// The visit of a value that is new to the walk: the place itself, then what the turn makes of the calls on its way.
pub(super) fn anew(w: &mut Walk<Term>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    tc.m.meter.probe();
    let turns = &w.s.turns;
    if turns.within || !matches!(turns.turn, Some(Turn::First | Turn::Second)) {
        return w.anew(tc, p, v);
    }
    if let Some(new) = w.asks(tc, p, v, Is::Whole)? {
        return Ok(Some(new));
    }
    let shown = tc.read(v, w.reading);
    if w.s.turns.turn == Some(Turn::Second) {
        w.s.turns.within = shown.opened;
        let new = w.inside_of(tc, p, v);
        w.s.turns.within = false;
        return new;
    }
    // (restricted to a face, the term need not be stuck any more)
    let a = tc.m.force(w.s.a);
    if !a.stuck() {
        return w.inside_of(tc, p, v);
    }
    match in_arguments(w, tc, p, v, &shown)? {
        None => w.inside_of(tc, p, v),
        new => Ok(new),
    }
}

/// The first call on the way that may stay and has the term in its arguments, with those rewritten. A call may stay if it opens by a clause,
/// or if the value is blocked: else it may have dropped the argument.
#[inline(never)]
fn in_arguments(
    w: &mut Walk<Term>,
    tc: &mut Tc,
    p: &Place,
    v: Val,
    shown: &Shown,
) -> Res<Option<Tm>> {
    tc.m.meter.probe();
    let mut blocked = None;
    for &Passed {
        call,
        by_a_clause,
        through,
    } in &*shown.passed
    {
        if !by_a_clause && !*blocked.get_or_insert_with(|| is_blocked(tc, v)) {
            continue;
        }
