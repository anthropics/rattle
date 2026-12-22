






                    self.misses(tc, var.key);
                (frames, self.came_by.as_deref()),
                (self.b.missed.projected, self.missed_around) = had;
                (t, self.followed == t),
                b.applied.1 = true;
                b.eliminated = true;
                b.may_fit_late |= chance;
                b.missed.lasting |= b.applied.0;
                false
                if !yes {
                let had = (b.missed.projected, replace(&mut self.missed_around, true));
                let yes = self.takes_the_front(tc, cx, var, s, t);
                return false;
                self.b.late && self.takes_the_front(tc, cx, var, s, t)
                tc,
                yes
                }
            && has_a_chance(
            && reports
            );
            _ => false,
            _ if b.by_normal_forms => self.takes_the_front(tc, cx, var, s, t),
            _ if b.in_a_type => true,
            Frame::App(_) => {
            Frame::App(_) if self.under.is_some() => self.applied_under(tc, cx, var, s, t),
            Frame::App(_) if self.vars.sides => false,
            Frame::Elim(_) => {
            Frame::ExtApp(_) => false,
            Frame::Proj(_) => {
            if misfit || !yes {
            let ((.., misfit), yes) = beneath(tc, cx, self.vars, self.b, cases);
            let cases = |fit: &mut Fit, tc: &mut Tc| fit.frames(tc, cx, (s, from), (&its, front));
            return false;
            return false;
            return false;
            return self.alone_under(tc, cx, var, front);
            return true;
            return true;
            View::Rigid(d, ..) => tc.is_sealed(d),
            View::Var(_) => true,
            wild.push((var.key, t));
            }
            }
            }
            }
        (has_a_name || !named).then_some((its, front))
        (tc.is_stuck(t) && !tc.undetermined(t)).then_some(())?;
        (tc.m.kind_of(ty) == Some(Kind::Record)).then(|| tc.m.aux(ty))
        // (a late fit at an eliminator has to bear a reading of the cases under their binders)
        // (also where a variable with frames fits anything: the test may ask for the last try)
        if !self.frames(tc, cx, (s, from), (&its, front)) {
        if had {
        if is_late && self.under.is_none() {
        if let Some(wild) = &mut self.wild {
        if of_two_records(tc, var.ty, front) {
        if self.under.is_some() {
        let (had, from) = (self.b.of(var.key).is_some(), var.own as usize);
        let b = &mut *self.b;
        let chance = matches!(frames[0], Frame::Elim(_))
        let frames = &s.frames[var.own as usize..];
        let front = its.frames.len().checked_sub(n)?;
        let front = tc.cut(&its, front);
        let has_a_name = match tc.m.view(its.head) {
        let is_late = matches!(s.frames[from], Frame::Elim(_)) && !self.b.by_normal_forms;
        let its = tc.spine(t)?;
        let named = projected && !self.b.by_normal_forms;
        let projected = matches!(s.frames[from], Frame::Proj(_));
        let reports = !(self.b.in_a_type || self.b.by_normal_forms);
        let Some((its, front)) = self.front(tc, t, s.frames.len() - from, named) else {
        let t = tc.m.force(t);
        let ty = tc.m.force(ty);
        match frames[0] {
        return false;
        return false;
        return true;
        self.b.terms.push((var.key, front));
        self.kept.looks += 1;
        true
        |tc: &Tc, k| last(&to, tc, k),
        |tc: &Tc, k| last(came_by?, tc, k),
        }
        }
        }
        }
        }
        }
        }
        };
        };
    (frames, came_by): (&[Frame], Option<&Way>),
    (t, followed): (Val, bool),
    );
    /// `named`: only on a variable or a sealed constant.
    /// In a type only a projection is read, and under binders an application.
    /// The frames on the variable have to fit the last frames of a stuck place, and the variable stands for what lies before these.
    /// The spine of the place's head form, if that is stuck with `n` frames or more, and how many are left before these.
    if !followed && matches!(tc.m.view(head), View::Call(..) | View::Rigid(..)) {
    its.is_some_and(|its| declared(tc, ty).is_some_and(|ours| ours != its))
    let (Frame::Elim(ours), Some(Frame::Elim(e))) = (frames[0], facing) else {
    let (from, to) = (
    let (to, known) = (tc.way(t, 0), tc.m.force(t));
    let declared = |tc: &mut Tc, ty| {
    let facing = (its.frames.len().checked_sub(frames.len())).map(|k| its.frames[k]);
    let head = tc.head_of(t);
    let its = tc.own_type(v).and_then(|ty| declared(tc, ty));
    let last = |way: &Way, tc: &Tc, k| Some(DefId(tc.m.aux(way.calls.iter().nth_back(k)?.0)));
    let Some(its) = tc.spine(known).filter(|_| tc.is_stuck(known)) else {
    pub fn framed(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
    pub fn front(&mut self, tc: &mut Tc, t: Val, n: usize, named: bool) -> Option<(Spine, usize)> {
    pub fn takes_the_front(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
    tc.of_one_code((ours, &from), (e, &to))
    tc: &mut Tc,
    }
    }
    }
    }
    };
    };
    };
) -> bool {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A variable under frames: projected, eliminated or applied.
/// definition at its head is looked into only if it is the last that the match has followed to its end; else it has its chance unseen.
/// The variable's type and the value's are two different declared record types.
/// Whether a late fit may come about: the eliminator on the variable and the one that faces it may stem from one text. A place that has a
fn has_a_chance(
fn of_two_records(tc: &mut Tc, ty: Val, v: Val) -> bool {
impl Fit<'_> {
use antt_values::{Cx, DefId, Kind, Val, View};
use crate::tc::Tc;
use std::mem::replace;
use super::fit::Fit;
use super::under::beneath;
use super::{Frame, Spine, Var, Way};
}
}
}
