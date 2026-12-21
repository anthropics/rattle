// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Variables under frames that are settled elsewhere: by another part of the place, by a type, or by a look-up.

use super::fit::{At, Fit, Mark};
use super::types::Writing;
use super::{Binds, Costly, Frame, Key, Var};
use crate::tc::Tc;
use antt_values::{Cx, Set, Tag, Val, View};
use std::cell::OnceCell;
use std::mem::replace;

/// How many choices of notes one pair may try for its bundles. The notes as they stand are the first, and types in sight tell the others:
/// each variable that waits multiplies their number. Running out is not reported.
const CHOICES: u32 = 64;
/// So many values in sight cost one unit, so that a bound ends the walk.
const TO_A_UNIT: usize = 1024;

/// What may be looked up.
#[derive(Clone, Copy, Default)]
pub(super) struct Look<'r> {
    pub in_brackets: &'r [Key],
    /// in a round of `simp`
    pub in_a_round: bool,
    /// The term for whose sake it is looked up, also while types are matched; with its type, if that was given.
    pub place: (Val, Option<Val>),
}

/// Where a match has failed at a variable with frames.
#[derive(Clone, Copy, Default)]
pub(super) struct Misses {
    /// At a projected one. This is forgotten where the miss lies inside a call that did not fit, or inside a record value.
    pub projected: bool,
    /// at one whose note is a record value, or at an applied one whose note may be put in
    pub lasting: bool,
}

impl Misses {
    pub fn asks_for_bundles(self) -> bool {
        self.projected || self.lasting
    }

    pub fn or(self, other: Misses) -> Misses {
        Misses {
            projected: self.projected || other.projected,
            lasting: self.lasting || other.lasting,
        }
    }
}

/// The search for one pair.
struct Search<'r> {
    cx: Cx,
    place: Val,
    look: Look<'r>,
    /// how many choices may still be tried
    left: u32,
    /// once it has been asked: the place gets no look-up
    barred: Option<bool>,
}

/// The variables under frames that were taken for anything, with their places; and the types in sight there, once they are asked for.
type Wild = (Vec<(Key, Val)>, OnceCell<Vec<Val>>);

/// A pattern that has missed at a variable with frames, how far the notes went before it was read, and what the reading has left.
type Missed<'b> = (Val, Mark, &'b Binds);

impl Fit<'_> {
    /// A whole match.
    pub fn whole(&mut self, tc: &mut Tc, cx: Cx, (p, place): (Val, Val), look: Look) -> bool {
        let mut search = Search {
            cx,
            place,
            look,
            left: CHOICES - 1,
            barred: None,
        };
        let came_to = self.with_bundles(tc, &mut search, p);
        let put_in = came_to.filter(|&it| it != p).map(|it| (p, it));
        self.b.put_in.extend(put_in);
        came_to.is_some()
    }

    /// η loses no fit: if the reading fails after η has shown something, the answer is that without η.
    fn fit_or_without_eta(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val)) -> bool {
        let (mark, shown) = (self.mark(), std::mem::take(&mut self.b.shown_by_eta));
        let mut yes = self.fit(tc, cx, both, At::Unknown);
        if !yes && std::mem::take(&mut self.b.shown_by_eta) {
            self.back_to(mark);
            (self.eta, self.b.missed) = (false, Misses::default());
            yes = self.fit(tc, cx, both, At::Unknown);
            self.eta = true;
        }
        self.b.shown_by_eta |= shown;
        yes
    }

    /// The pattern that fits: as it is, which comes first, or with bundles put in. Of the search for these, only the notes of the
    /// reading that fits are kept, with the reports that tell what they are worth.
    fn with_bundles(&mut self, tc: &mut Tc, s: &mut Search, p: Val) -> Option<Val> {
        tc.m.meter.probe();
        let mark = self.mark();
        self.b.missed = Misses::default();
        if self.fit_or_without_eta(tc, s.cx, (p, s.place)) {
            return Some(p);
        }
        (self.b.missed.asks_for_bundles() && !self.vars.sides).then_some(())?;
        let left = self.b.clone();
        let came_to = self.settle(tc, s, (p, mark, &left));
        if came_to.is_none() {
            self.back_to(mark);
        }
        let (found, b) = (replace(self.b, left), &mut *self.b);
        if came_to.is_some() {
            (b.terms, b.levels) = (found.terms, found.levels);
            (b.unread, b.numeral, b.shown_by_eta) =
                (found.unread, found.numeral, found.shown_by_eta);
        }
        came_to
    }

    /// After a field of a record value. Lemmas on records that are made of a bundle's fields would be read against every such record,
    /// so a miss in there waits for another road. That is asked for only if no miss outside tells as much.
    pub fn missed_in_a_record(&mut self, tc: &mut Tc, before: Misses) {
        let (missed, roads) = (&mut self.b.missed, &tc.matcher.other_roads);
        let is_told = before.projected || self.missed_around;
        let counts = || self.b.by_normal_forms || if is_told { roads.on } else { roads.asked() };
        missed.projected = missed.projected && counts();
        *missed = missed.or(before);
    }

    /// A projected variable has not fitted.
    pub fn misses(&mut self, tc: &mut Tc, key: Key) {
        self.b.missed.projected = true;
        self.b.missed.lasting |= self.b.of(key).is_some_and(|it| is_a_record(tc, it));
    }

    /// The pattern, with bundles put in, that fits. First it has to fit with each variable under frames taken for anything, and the
    /// notes' types have to fit their variables'.
    fn settle(&mut self, tc: &mut Tc, s: &mut Search, missed: Missed) -> Option<Val> {
        self.back_to(missed.1);
        self.wild = Some(Vec::new());
        let both = (missed.0, s.place);
        let fits =
            self.anew(|fit| fit.fit(tc, s.cx, both, At::Unknown) && fit.types_of_notes(tc, s.cx));
        let wild = self.wild.take().filter(|_| fits)?;
        self.put_in(tc, s, missed, &(wild, OnceCell::new()))
    }

    /// Each note's type is held against its variable's.
    fn types_of_notes(&mut self, tc: &mut Tc, cx: Cx) -> bool {
        let lenient = replace(&mut self.b.in_a_type, true);
        let (mut k, mut yes) = (0, true);
        while let Some(&note) = self.b.terms.get(k).filter(|_| yes) {
            let both = self.types_of(tc, cx, note);
            yes = both.is_none_or(|both| self.fit(tc, cx, both, At::Unknown));
            k += 1;
        }
        self.b.in_a_type = lenient;
        yes
    }

    /// If the notes or look-ups settle a bundle, the pattern is read again over the variables that are left, with the notes that were
    /// put in behind the earlier ones. Else what is in sight may tell more.
    fn put_in(
        &mut self,
        tc: &mut Tc,
        s: &mut Search,
        missed @ (p, mark, had): Missed,
        wild: &Wild,
    ) -> Option<Val> {
        tc.m.meter.probe();
        let (all, in_brackets) = (self.vars.terms, s.look.in_brackets);
        let framed = Vec::from_iter(all.iter().map(|it| wild.0.iter().any(|w| w.0 == it.key)));
        let open = |fit: &Self, it: &Var| fit.b.of(it.key).is_none();
        let sought = |fit: &Self, it: &Var| open(fit, it) && in_brackets.contains(&it.key);
        let last = (all.iter().zip(&framed)).rposition(|(it, &framed)| framed && sought(self, it));
        let shown = |(it, &framed): (&Var, &bool)| framed && self.settles(tc, self.b.of(it.key));
        (last.is_some() || all.iter().zip(&framed).any(shown)).then_some(())?;
        let levels = self.b.levels.clone();
        let mut writing = tc.writing(s.cx, all, &levels);
