

























                        && awaited.iter().any(|&it| fit.b.of(it).is_some())
                        && fit.types_of_notes(tc, s.cx)
                    continue;
                    fit.fit(tc, s.cx, (teller.ty, its), At::Unknown)
                    replace(&mut b.levels, had.1.clone()),
                    replace(&mut b.terms, had.0.clone()),
                    typed.push((key, it));
                    writing.put(k, var, it);
                (found.unread, found.numeral, found.shown_by_eta);
                (None, Key::Blank(_)) => {}
                (None, Key::Rigid(l)) => writing.put(k, var, tc.m.var(l as usize, ty)),
                (Some(it), key) => {
                );
                _ => None,
                _ if waits => None,
                break;
                let b = &mut *self.b;
                let notes = (
                let tells = self.anew(|fit| {
                None if sought && levels_are_known => self.look_up(tc, s, ty),
                return came_to;
                self.b.terms.push(note);
                self.wild = Some(Vec::new());
                Some(_) if levels_are_known => return None,
                Some(it) if tc.is_of(s.cx, it, ty) => note,
                told.extend(tells.then_some(notes));
                || (left.iter()).any(|it| blanks.iter().any(|&b| it.key == Key::Blank(b)));
                }
                });
            && !(types.iter()).any(|&it| tc.m.conv_ty(cx.depth as usize, it, ty))
            && let Some(ty) = tc.type_in(cx, v)
            (_, View::Con(_, parts)) => work.extend(parts.iter()),
            (b.terms, b.levels) = (found.terms, found.levels);
            (b.unread, b.numeral, b.shown_by_eta) =
            (self.b.terms, self.b.levels) = notes;
            (self.eta, self.b.missed) = (false, Misses::default());
            (Some(s), _) => work.extend(s.arguments()),
            _ => work.extend(tc.constant(v).iter().flat_map(|it| it.1.iter())),
            barred: None,
            continue;
            cx,
            for &its in wild.1.get_or_init(|| in_sight(tc, s.cx, &wild.0)) {
            if !told.is_empty() {
            if came_to.is_some() {
            if self.b.of(note.0).is_none() {
            k += 1;
            lasting: self.lasting || other.lasting,
            left.push(Var { ty, ..*var });
            left: CHOICES - 1,
            let (before, after) = all.split_at(last?);
            let (text, last) = (tc.written_over(writing, var.ty)?, all.len() as u32 - 1);
            let awaited = Vec::from_iter(before.iter().filter(plain).map(|it| it.key));
            let both = self.types_of(tc, cx, note);
            let came_to = self.put_in(tc, s, missed, wild);
            let later = Vec::from_iter(after.iter().filter(plain).copied());
            let mut blanks = Vec::new();
            let note = self.b.of(var.key).filter(|_| k <= reach);
            let plain = |it: &&Var| open(self, it) && !in_brackets.contains(&it.key);
            let sought = note.is_none() && framed[k] && in_brackets.contains(&var.key);
            let ty = writing.value(tc, text);
            let value = match note {
            let waits = (open.iter()).any(|&j| tc.m.terms.mentions(text, last - j, last - j + 1))
            look,
            match (value, var.key) {
            open.push(k as u32);
            place,
            projected: self.projected || other.projected,
            return None;
            return self.told_in_sight(tc, s, missed, (&awaited, &later), wild);
            return Some(p);
            s.left = s.left.checked_sub(1)?;
            self.anew(|fit| fit.fit(tc, s.cx, both, At::Unknown) && fit.types_of_notes(tc, s.cx));
            self.back_to(mark);
            self.back_to(mark);
            self.eta = true;
            serves = serves || framed[k] && (sought && value.is_some() || self.settles(tc, value));
            tc.look_ups += 1;
            tc.m.open_blanks_of(text, &mut blanks);
            types.push(ty);
            yes = both.is_none_or(|both| self.fit(tc, cx, both, At::Unknown));
            yes = self.fit(tc, cx, both, At::Unknown);
            }
            }
            }
            }
            }
            };
        && (marks.iter().skip(given).flatten()).any(|it| it.instance)
        && marks.iter().take(given).all(Option::is_some)
        &mut self,
        &mut self,
        &mut self,
        (!awaited.is_empty() && tc.is_still_paid(Costly::AtInstances)).then_some(())?;
        (awaited, later): (&[Key], &[Var]),
        (is_a_record(tc, found) || tc.matcher.other_roads.asked()).then_some(found)
        (last.is_some() || all.iter().zip(&framed).any(shown)).then_some(())?;
        (self.b.in_a_type, self.wild) = (lenient, None);
        (self.b.missed.asks_for_bundles() && !self.vars.sides).then_some(())?;
        (self.b.unread, self.b.shown_by_eta) = (had.unread, had.shown_by_eta);
        *missed = missed.or(before);
        came_to
        came_to.is_some()
        for (k, var) in all.iter().enumerate() {
        for note in typed {
        for notes in told {
        for teller in later {
        framed: &[bool],
        if !seen.insert(v) {
        if !yes && std::mem::take(&mut self.b.shown_by_eta) {
        if (v.neutral() || antt_values::Machine::is_literal(v))
        if *(s.barred).get_or_insert_with(|| gets_no_look_up(tc, s.cx, s.look)) {
        if came_to.is_none() {
        if came_to.is_some() {
        if self.fit_or_without_eta(tc, s.cx, (p, s.place)) {
        let (all, in_brackets) = (self.vars.terms, s.look.in_brackets);
        let (all, in_brackets) = (self.vars.terms, s.look.in_brackets);
        let (found, b) = (replace(self.b, left), &mut *self.b);
        let (mark, shown) = (self.mark(), std::mem::take(&mut self.b.shown_by_eta));
        let (missed, roads) = (&mut self.b.missed, &tc.matcher.other_roads);
        let (mut k, mut yes) = (0, true);
        let (mut typed, mut left, mut open) = (Vec::new(), Vec::<Var>::new(), Vec::new());
        let both = (missed.0, s.place);
        let came_to = self.settle(tc, s, (p, mark, &left));
        let came_to = self.with_bundles(tc, &mut search, p);
        let counts = || self.b.by_normal_forms || if is_told { roads.on } else { roads.asked() };
        let fits =
        let found = tc.look_up(s.cx, ty)?;
        let framed = Vec::from_iter(all.iter().map(|it| wild.0.iter().any(|w| w.0 == it.key)));
        let had = (self.b.terms.clone(), self.b.levels.clone());
        let is_told = before.projected || self.missed_around;
        let last = (all.iter().zip(&framed)).rposition(|(it, &framed)| framed && sought(self, it));
        let left = self.b.clone();
        let lenient = replace(&mut self.b.in_a_type, true);
        let lenient = replace(&mut self.b.in_a_type, true);
        let levels = self.b.levels.clone();
        let levels_are_known = self.b.has_each_of(self.vars.levels);
        let mark = self.mark();
        let may_serve = |it: &Var| self.b.of(it.key).is_some() || in_brackets.contains(&it.key);
        let mut search = Search {
        let mut serves = false;
        let mut told = Vec::new();
        let mut writing = tc.writing(s.cx, all, &levels);
        let mut yes = self.fit(tc, cx, both, At::Unknown);
        let new = tc.write_in(&writing, p)?;
        let open = |fit: &Self, it: &Var| fit.b.of(it.key).is_none();
        let put_in = came_to.filter(|&it| it != p).map(|it| (p, it));
        let reach = (all.iter().zip(framed)).rposition(|(it, &framed)| framed && may_serve(it))?;
        let shown = |(it, &framed): (&Var, &bool)| framed && self.settles(tc, self.b.of(it.key));
        let Some((typed, left)) = self.along(tc, s, &framed, &mut writing) else {
        let sought = |fit: &Self, it: &Var| open(fit, it) && in_brackets.contains(&it.key);
        let v = tc.fold(v);
        let wild = self.wild.take().filter(|_| fits)?;
        match (tc.spine(v), tc.m.view(v)) {
        missed @ (p, mark, had): Missed,
        missed.projected = missed.projected && counts();
        missed: Missed,
        Misses {
        None
        return false;
        return false;
        return false;
        s: &mut Search,
        s: &mut Search,
        s: &mut Search,
        self.b.in_a_type = lenient;
        self.b.levels.clone_from(&levels);
        self.b.missed = Misses::default();
        self.b.missed.lasting |= self.b.of(key).is_some_and(|it| is_a_record(tc, it));
        self.b.missed.projected = true;
        self.b.put_in.extend(put_in);
        self.b.shown_by_eta |= shown;
        self.back_to(mark);
        self.back_to(missed.1);
        self.over(&left, |fit| fit.with_bundles(tc, s, new))
        self.projected || self.lasting
        self.put_in(tc, s, missed, &(wild, OnceCell::new()))
        self.wild = Some(Vec::new());
        serves.then_some((typed, left))
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.tick(u64::from(seen.len() % TO_A_UNIT == 0));
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        value.is_some_and(|it| self.b.applied.0 || is_a_record(tc, it))
        while let Some(&note) = self.b.terms.get(k).filter(|_| yes) {
        wild: &Wild,
        wild: &Wild,
        writing: &mut Writing,
        yes
        yes
        {
        || (ty.or_else(|| tc.own_type(t))).is_some_and(|ty| tc.has_one_element(cx, ty))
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
        };
        };
    ) -> Option<(Vec<(Key, Val)>, Vec<Var>)> {
    ) -> Option<Val> {
    ) -> Option<Val> {
    /// A look-up may wait for an earlier variable, which the type of a later one may tell, held against the types in sight.
    /// A projected variable has not fitted.
    /// A whole match.
    /// After a field of a record value. Lemmas on records that are made of a bundle's fields would be read against every such record,
    /// At a projected one. This is forgotten where the miss lies inside a call that did not fit, or inside a record value.
    /// at one whose note is a record value, or at an applied one whose note may be put in
    /// Each note's type is held against its variable's.
    /// fails while a level is open, is left out. Gives the values, and the variables that have none at their types; nothing, if a
    /// Goes along the telescope, and writes each variable's type with the values so far. Up to the last variable under frames that may be
    /// how many choices may still be tried
    /// If the notes or look-ups settle a bundle, the pattern is read again over the variables that are left, with the notes that were
    /// in a round of `simp`
    /// note has another type or no bundle is settled.
    /// notes' types have to fit their variables'.
    /// once it has been asked: the place gets no look-up
    /// put in behind the earlier ones. Else what is in sight may tell more.
    /// reading that fits are kept, with the reports that tell what they are worth.
    /// settled, a note is put in if it has its type, and so is what a look-up finds. One whose type names an open variable, or that
    /// so a miss in there waits for another road. That is asked for only if no miss outside tells as much.
    /// The first that tells something is taken. Neither kind stands in `⦃ ⦄`.
    /// The pattern that fits: as it is, which comes first, or with bundles put in. Of the search for these, only the notes of the
    /// The pattern, with bundles put in, that fits. First it has to fit with each variable under frames taken for anything, and the
    /// The term for whose sake it is looked up, also while types are matched; with its type, if that was given.
    /// What a look-up finds, if it is a record value or other roads are open. One that is barred counts as made.
    /// Whether the pattern may fit once this stands for a variable under frames.
    /// η loses no fit: if the reading fails after η has shown something, the answer is that without η.
    barred: Option<bool>,
    cx: Cx,
    fn along(
    fn fit_or_without_eta(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val)) -> bool {
    fn look_up(&mut self, tc: &mut Tc, s: &mut Search, ty: Val) -> Option<Val> {
    fn put_in(
    fn settle(&mut self, tc: &mut Tc, s: &mut Search, missed: Missed) -> Option<Val> {
    fn settles(&self, tc: &mut Tc, value: Option<Val>) -> bool {
    fn told_in_sight(
    fn types_of_notes(&mut self, tc: &mut Tc, cx: Cx) -> bool {
    fn with_bundles(&mut self, tc: &mut Tc, s: &mut Search, p: Val) -> Option<Val> {
    left: u32,
    let (given, marks) = (s.frames.len(), &row.telescope);
    let (mut seen, mut types) = (Set::default(), Vec::<Val>::new());
    let (t, ty) = (tc.m.open(look.place.0), look.place.1);
    let (View::Call(d, ..) | View::Rigid(d, ..)) = tc.m.view(s.head) else {
    let mut work = std::collections::VecDeque::from_iter(places.iter().map(|it| it.1));
    let Some(row) = tc.row_of_def(d) else {
    let Some(s) = tc.spine(t) else {
    look.in_a_round && lacks_an_instance(tc, t)
    look: Look<'r>,
    place: Val,
    pub fn asks_for_bundles(self) -> bool {
    pub fn missed_in_a_record(&mut self, tc: &mut Tc, before: Misses) {
    pub fn misses(&mut self, tc: &mut Tc, key: Key) {
    pub fn or(self, other: Misses) -> Misses {
    pub fn whole(&mut self, tc: &mut Tc, cx: Cx, (p, place): (Val, Val), look: Look) -> bool {
    pub in_a_round: bool,
    pub in_brackets: &'r [Key],
    pub lasting: bool,
    pub place: (Val, Option<Val>),
    pub projected: bool,
    s.frames.iter().all(|it| matches!(it, Frame::App(_)))
    tc.m.force(v).tag() == Tag::Rec
    types
    while let Some(v) = work.pop_front() {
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
    };
    };
    };
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Variables under frames that are settled elsewhere: by another part of the place, by a type, or by a look-up.
/// A call that has been given implicit arguments only, and still lacks one in `⦃ ⦄`.
/// A pattern that has missed at a variable with frames, how far the notes went before it was read, and what the reading has left.
/// each variable that waits multiplies their number. Running out is not reported.
/// How many choices of notes one pair may try for its bundles. The notes as they stand are the first, and types in sight tell the others:
/// So many values in sight cost one unit, so that a bound ends the walk.
/// The search for one pair.
/// The types of the calls, stuck values and literals at these places and inside them, the outer first, each once.
/// The variables under frames that were taken for anything, with their places; and the types in sight there, once they are asked for.
/// What may be looked up.
/// Where a match has failed at a variable with frames.
/// η makes all elements of the place's type equal; or, in a round of `simp`, the place is a call that has not come to its explicit arguments.
const CHOICES: u32 = 64;
const TO_A_UNIT: usize = 1024;
fn gets_no_look_up(tc: &mut Tc, cx: Cx, look: Look) -> bool {
fn in_sight(tc: &mut Tc, cx: Cx, places: &[(Key, Val)]) -> Vec<Val> {
fn is_a_record(tc: &mut Tc, v: Val) -> bool {
fn lacks_an_instance(tc: &mut Tc, t: Val) -> bool {
impl Fit<'_> {
impl Misses {
pub(super) struct Look<'r> {
pub(super) struct Misses {
struct Search<'r> {
type Missed<'b> = (Val, Mark, &'b Binds);
type Wild = (Vec<(Key, Val)>, OnceCell<Vec<Val>>);
use antt_values::{Cx, Set, Tag, Val, View};
use crate::tc::Tc;
use std::cell::OnceCell;
use std::mem::replace;
use super::fit::{At, Fit, Mark};
use super::types::Writing;
use super::{Binds, Costly, Frame, Key, Var};
}
}
}
}
}
}
}
}
}
