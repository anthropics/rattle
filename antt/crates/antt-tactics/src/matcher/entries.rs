// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The entries by which tactics match.

use super::bundles::Look;
use super::fit::{At, Fit};
use super::under::beneath;
use super::{Binds, Costly, Frame, HeldBack, LooksUp, Noted, Vars};
use crate::tc::Tc;
use antt_values::{Cx, Lenv, Set, Val, View};

/// The steps of a late look under a place's binders.
const A_PLACE: u64 = 100_000;

/// A term with its type, and a place with its type if that is known.
type Typed = ((Val, Val), (Val, Option<Val>));

#[derive(PartialEq)]
enum Fits {
    Yes,
    NotTheTerms,
    NotTheTypes,
}

impl Fit<'_> {
    /// The terms, their types, then each note's type against its variable's. Before a look-up the types may tell which instance is wanted.
    fn candidate(mut self, tc: &mut Tc, cx: Cx, ((p, ty), (t, its)): Typed, look: Look) -> Fits {
        let types = its.map(|its| (ty, its));
        let first = types.filter(|_| !look.in_brackets.is_empty());
        if first.is_some_and(|both| !self.types_match(tc, cx, both, look)) {
            return Fits::NotTheTypes;
        }
        if !self.whole(tc, cx, (p, t), look) {
            return Fits::NotTheTerms;
        }
        if types.is_some_and(|both| !self.types(tc, cx, both, look)) {
            return Fits::NotTheTypes;
        }
        let mut k = 0;
        while let Some(&note) = self.b.terms.get(k) {
            let both = self.types_of(tc, cx, note);
            if both.is_some_and(|both| !self.types(tc, cx, both, look)) {
                return Fits::NotTheTypes;
            }
            k += 1;
        }
        Fits::Yes
    }

    /// Two types, read for their notes alone.
    fn types_match(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), look: Look) -> bool {
        let had = (self.b.unread, self.b.numeral);
        self.b.in_a_type = true;
        let yes = self.whole(tc, cx, both, look);
        (self.b.unread, self.b.numeral) = had;
        self.b.in_a_type = false;
        yes
    }

    /// The same; one in which nothing is sought may also fit by conversion.
    fn types(&mut self, tc: &mut Tc, cx: Cx, (ty, its): (Val, Val), look: Look) -> bool {
        self.types_match(tc, cx, (ty, its), look)
            || self.has_nothing_to_find(tc, ty) && tc.m.conv_ty(cx.depth as usize, ty, its)
    }
}

impl<'r> LooksUp<'r> {
    fn look(self, place: (Val, Option<Val>)) -> Look<'r> {
        let on = self.round != Some(true);
        Look {
            in_brackets: if on { self.in_brackets } else { &[] },
            in_a_round: self.round.is_some(),
            place,
        }
    }

    /// With no look-up.
    fn first_try(self, tc: &mut Tc, cx: Cx, vars: Vars, both: Typed) -> (Fits, Binds) {
        let mut b = Binds::default();
        let fit = Fit::new(vars, &mut b, true, self.fired);
        (fit.candidate(tc, cx, both, Look::default()), b)
    }

    /// With look-ups and late fits.
    fn second_try(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
        both: Typed,
        applied: bool,
    ) -> Option<Binds> {
        let mut b = Binds::default();
        (b.late, b.applied.0) = (true, applied);
        let fit = Fit::new(vars, &mut b, true, self.fired);
        (fit.candidate(tc, cx, both, self.look(both.1)) == Fits::Yes).then_some(b)
    }

    /// [`Tc::instance`] with η, look-ups and `fired`. After a no that reports `may_fit_late` or an applied variable, `late` is asked; if it is on, the
    /// match is made again from the notes as they were handed in, with `late` and `applied.0` set, and `b` is what that leaves.
    pub fn instance(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
        (p, t): (Val, Val),
        b: &mut Binds,
    ) -> bool {
        let given = b.clone();
        let look = self.look((t, None));
        if Fit::new(vars, b, true, self.fired).whole(tc, cx, (p, t), look) {
            return true;
        }
        if !((b.may_fit_late || b.applied.1) && self.late.is_none_or(HeldBack::asked)) {
            return false;
        }
        *b = given;
        (b.late, b.applied.0) = (true, true);
        Fit::new(vars, b, true, self.fired).whole(tc, cx, (p, t), look)
    }

    /// [`Tc::candidate`] with η and `fired`, at first with no look-up. After a no on the terms it tries again, with look-ups and `late` set: if a projection
    /// has missed, variables stand in brackets and [`Costly::AtInstances`] has not run out; or if a late fit or an applied variable was reported, and `self.late` is absent or on.
    pub fn candidate(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
        pattern: (Val, Val),
        place: (Val, Option<Val>),
    ) -> Option<Binds> {
        let (fits, first) = self.first_try(tc, cx, vars, (pattern, place));
        if fits != Fits::NotTheTerms {
            return (fits == Fits::Yes).then_some(first);
        }
        let looks_up = !self.in_brackets.is_empty()
            && first.missed.projected
            && tc.is_still_paid(Costly::AtInstances);
        let late =
            || (first.may_fit_late || first.applied.1) && self.late.is_none_or(HeldBack::asked);
        (looks_up || late()).then_some(())?;
        self.second_try(
            tc,
            cx,
            vars,
            (pattern, place),
            self.late.is_none_or(|it| it.on),
        )
    }

    /// Like `candidate`, for callers that rank what they get: `late` in the result tells a fit by η or by the second try, which `self.late` does not gate.
    /// That try follows any eliminated variable, a missed projection that may be looked up, or an applied variable under `applied.0`.
    /// `applied.0` is given as in [`Binds::applied`]; `applied.1` is raised if the first try failed on the term and had met an applied variable.
    pub fn late_candidate(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
