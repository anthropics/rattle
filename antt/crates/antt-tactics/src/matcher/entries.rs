






















                    .flat_map(|&(a, b, ty)| [ty, a, b].map(here)),
                    .iter()
                    cx = inner;
                    earlier.push(x);
                    into.extend(s.arguments().map(here));
                    into.push((cx, ty));
                    let (inner, x) = self.m.assume(cx, ty);
                    let ty = self.m.eval_with(self.m.scope_of(t), &earlier, field);
                && !(b.unread && self.beneath(cx, vars, (p, t), &b).2)
                && !b.numeral
                continue;
                for &field in fields {
                if !sealed && s.frames.iter().all(|it| matches!(it, Frame::App(_))) {
                into.extend([(cx, dom), (inner, self.m.pi_cod(t, x))]);
                let (inner, x) = self.m.assume(cx, dom);
                let (mut cx, mut earlier) = (cx, Vec::new());
                let dom = self.m.open(dom);
                let dom = self.m.pi_dom(t);
                let sealed = matches!(self.m.view(s.head), View::Rigid(d, ..) if self.is_sealed(d));
                let Some(s) = self.spine(t) else { return };
                return Fits::NotTheTypes;
                return true;
                self.ends(t)
                }
                }
            && first.missed.projected
            && tc.is_still_paid(Costly::AtInstances);
            (pattern, place),
            ),
            .iter()
            .map_or(p, |it| it.1);
            .put_in
            .rfind(|it| it.0 == p)
            _ => into.extend(self.constant(t).iter().flat_map(|it| it.1.iter().map(here))),
            _ if t.stuck() => {
            _ if t.waits() => {}
            cx,
            first.late = first.shown_by_eta;
            first.missed.projected && !self.in_brackets.is_empty() && self.round != Some(true);
            fit.fit(tc, cx, (p, t), At::Unknown)
            if !seen.insert(t) {
            if both.is_some_and(|both| !self.types(tc, cx, both, look)) {
            if self.instance(cx, vars, (p, t), &mut b)
            in_a_round: self.round.is_some(),
            in_brackets: if on { self.in_brackets } else { &[] },
            k += 1;
            let both = self.types_of(tc, cx, note);
            let from = work.len();
            let head = self.head_of(t);
            let held = Lenv::of(self.m.part(head, 0)).held();
            let mut b = Binds::default();
            let t = self.fold(t);
            place,
            return (fits == Fits::Yes).then_some(first);
            return (fits == Fits::Yes).then_some(first);
            return false;
            return Fits::NotTheTerms;
            return Fits::NotTheTypes;
            return Fits::NotTheTypes;
            return true;
            self.lasting_parts(cx, t, &mut work);
            self.late.is_none_or(|it| it.on),
            self.m.body_text(d, held).is_none()
            tc,
            vars,
            View::Con(_, parts) | View::Rec(_, parts) => into.extend(parts.iter().map(here)),
            View::Ext(..) => into.extend(
            View::Pi(..) => {
            View::RecTy(_, fields) => {
            work[from..].reverse();
            {
            || (first.may_fit_late || first.applied.1) && self.late.is_none_or(HeldBack::asked);
            || self.has_nothing_to_find(tc, ty) && tc.m.conv_ty(cx.depth as usize, ty, its)
            }
            }
            }
            }
            }
            }
        &mut self,
        &mut self,
        &mut self,
        (!misfit).then_some(())?;
        (b.late, b.applied.0) = (true, applied);
        (b.late, b.applied.0) = (true, true);
        (first.eliminated || looks_up || first.applied.1 && applied.0).then_some(())?;
        (fit.candidate(self, cx, (pattern, place), Look::default()) == Fits::Yes).then_some(b)
        (fit.candidate(tc, cx, both, Look::default()), b)
        (fit.candidate(tc, cx, both, self.look(both.1)) == Fits::Yes).then_some(b)
        (looks_up || late()).then_some(())?;
        (p, t): (Val, Val),
        (p, t): (Val, Val),
        (self.b.unread, self.b.numeral) = had;
        )
        *b = given;
        .0
        // (a call with no body is as good as stuck)
        applied.1 |= first.applied.1;
        applied: &mut (bool, bool),
        applied: bool,
        b.give_up_at = outer;
        b.give_up_at = Some(outer.map_or(own, |it| it.min(own)));
        b.levels.extend(levels);
        b.terms.extend(terms);
        b.unread && self.read_a_place_on(cx, vars, both, b) == Some(true)
        b: &mut Binds,
        b: &mut Binds,
        b: &mut Binds,
        beneath(self, cx, vars, firm, |fit, tc| {
        both: (Val, Val),
        both: Typed,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        done
        false
        Fit::new(vars, b, false, None).whole(self, cx, (p, t), Look::default())
        Fit::new(vars, b, true, None).whole(self, cx, (p, t), Look::default())
        Fit::new(vars, b, true, self.fired).whole(tc, cx, (p, t), look)
        Fits::Yes
        if !((b.may_fit_late || b.applied.1) && self.late.is_none_or(HeldBack::asked)) {
        if !self.whole(tc, cx, (p, t), look) {
        if first.is_some_and(|both| !self.types_match(tc, cx, both, look)) {
        if Fit::new(vars, b, true, self.fired).whole(tc, cx, (p, t), look) {
        if fits != Fits::NotTheTerms {
        if fits != Fits::NotTheTerms {
        if types.is_some_and(|both| !self.types(tc, cx, both, look)) {
        let (fits, first) = self.first_try(tc, cx, vars, (pattern, place));
        let (fits, mut first) = self.first_try(tc, cx, vars, (pattern, place));
        let (mut work, mut seen) = (vec![(cx, t)], Set::default());
        let (outer, own) = (b.give_up_at, self.steps() + A_PLACE);
        let (t, here) = (if bare { self.unfolding(t) } else { t }, |it| (cx, it));
        let (terms, levels, misfit) = self.beneath(cx, vars, both, b);
        let any = !(terms.is_empty() && levels.is_empty());
        let bare = self.called(t).is_some_and(|d| {
        let done = self.read_on(cx, vars, both, b);
        let first = types.filter(|_| !look.in_brackets.is_empty());
        let fit = Fit::new(vars, &mut b, false, None);
        let fit = Fit::new(vars, &mut b, true, self.fired);
        let fit = Fit::new(vars, &mut b, true, self.fired);
        let given = b.clone();
        let had = (self.b.unread, self.b.numeral);
        let late =
        let look = self.look((t, None));
        let looks_up =
        let looks_up = !self.in_brackets.is_empty()
        let mut b = Binds::default();
        let mut b = Binds::default();
        let mut b = Binds::default();
        let mut k = 0;
        let on = self.round != Some(true);
        let p = firm
        let types = its.map(|its| (ty, its));
        let yes = self.whole(tc, cx, both, look);
        Look {
        match self.m.view(t) {
        pattern: (Val, Val),
        pattern: (Val, Val),
        pattern: (Val, Val),
        place: (Val, Option<Val>),
        place: (Val, Option<Val>),
        place: (Val, Option<Val>),
        self,
        self,
        self,
        self,
        self.b.in_a_type = false;
        self.b.in_a_type = true;
        self.second_try(
        self.second_try(tc, cx, vars, (pattern, place), applied.0)
        self.types_match(tc, cx, (ty, its), look)
        Some(any)
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        vars: Vars,
        vars: Vars,
        vars: Vars,
        vars: Vars,
        vars: Vars,
        vars: Vars,
        vars: Vars,
        while let Some(&note) = self.b.terms.get(k) {
        while let Some((cx, t)) = work.pop() {
        yes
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
        })
        });
    ) -> bool {
    ) -> bool {
    ) -> Option<Binds> {
    ) -> Option<Binds> {
    ) -> Option<Binds> {
    ) -> Option<Binds> {
    ) -> Option<bool> {
    /// [`Tc::beneath`], with the new notes appended to `b`. `Some`: whether there were any. `None`: a misfit, and `b` is unchanged.
    /// [`Tc::candidate`] with η and `fired`, at first with no look-up. After a no on the terms it tries again, with look-ups and `late` set: if a projection
    /// [`Tc::instance`] with η, look-ups and `fired`. After a no that reports `may_fit_late` or an applied variable, `late` is asked; if it is on, the
    /// [`Tc::read_a_place_on`] if `b.unread`; true just if that has added something.
    /// `applied.0` is given as in [`Binds::applied`]; `applied.1` is raised if the first try failed on the term and had met an applied variable.
    /// among them functions applied to distinct bound variables. What it finds is provisional.
    /// From no notes: the terms are matched, then their types (if the place's is given), then each note's type against its variable's,
    /// has missed, variables stand in brackets and [`Costly::AtInstances`] has not run out; or if a late fit or an applied variable was reported, and `self.late` is absent or on.
    /// Like `candidate`, for callers that rank what they get: `late` in the result tells a fit by η or by the second try, which `self.late` does not gate.
    /// match is made again from the notes as they were handed in, with `late` and `applied.0` set, and `b` is what that leaves.
    /// notes that this brings included. `unread` and `numeral` in the result speak of the terms alone, and `in_a_type` is unset.
    /// That try follows any eliminated variable, a missed projection that may be looked up, or an applied variable under `applied.0`.
    /// The first reading of pattern against place, with no η at records, no look-up and no `fired`. A yes is a proposal: the caller holds
    /// the notes to their types and converts. After a no, `b` may keep notes and reports from the attempt.
    /// The parts of a folded value that no computation throws away.
    /// The same with η at records.
    /// The same, giving up after 100,000 steps or at `b.give_up_at`, which is left as it was.
    /// The same; one in which nothing is sought may also fit by conversion.
    /// The second reading, after a first one has said yes with `firm`, whose notes stand. It finds variables that show only under binders,
    /// The terms, their types, then each note's type against its variable's. Before a look-up the types may tell which instance is wanted.
    /// Two types, read for their notes alone.
    /// Whether `p` fits `t` or a part of `t` that survives all computation. `simp` asks, to see that an equation would fit its own result.
    /// With look-ups and late fits.
    /// With no look-up.
    fn candidate(mut self, tc: &mut Tc, cx: Cx, ((p, ty), (t, its)): Typed, look: Look) -> Fits {
    fn first_try(self, tc: &mut Tc, cx: Cx, vars: Vars, both: Typed) -> (Fits, Binds) {
    fn lasting_parts(&mut self, cx: Cx, t: Val, into: &mut Vec<(Cx, Val)>) {
    fn look(self, place: (Val, Option<Val>)) -> Look<'r> {
    fn second_try(
    fn types(&mut self, tc: &mut Tc, cx: Cx, (ty, its): (Val, Val), look: Look) -> bool {
    fn types_match(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), look: Look) -> bool {
    NotTheTerms,
    NotTheTypes,
    pub fn beneath(&mut self, cx: Cx, vars: Vars, (p, t): (Val, Val), firm: &Binds) -> Noted {
    pub fn candidate(
    pub fn candidate(
    pub fn holds_an_instance(&mut self, cx: Cx, vars: Vars, p: Val, t: Val) -> bool {
    pub fn instance(
    pub fn instance(&mut self, cx: Cx, vars: Vars, (p, t): (Val, Val), b: &mut Binds) -> bool {
    pub fn instance_by_eta(
    pub fn late_candidate(
    pub fn read_a_place_on(
    pub fn read_on(&mut self, cx: Cx, vars: Vars, both: (Val, Val), b: &mut Binds) -> Option<bool> {
    pub fn read_on_late(&mut self, cx: Cx, vars: Vars, both: (Val, Val), b: &mut Binds) -> bool {
    Yes,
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
    }
#[derive(PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The entries by which tactics match.
/// A term with its type, and a place with its type if that is known.
/// The steps of a late look under a place's binders.
const A_PLACE: u64 = 100_000;
enum Fits {
impl Fit<'_> {
impl Tc<'_, '_> {
impl<'r> LooksUp<'r> {
type Typed = ((Val, Val), (Val, Option<Val>));
use antt_values::{Cx, Lenv, Set, Val, View};
use crate::tc::Tc;
use super::bundles::Look;
use super::fit::{At, Fit};
use super::under::beneath;
use super::{Binds, Costly, Frame, HeldBack, LooksUp, Noted, Vars};
}
}
}
}
