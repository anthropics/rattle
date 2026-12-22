










                continue;
                return false;
            && !p.meta()
            && !tc.names_a_rigid(p);
            .filter(|it| self.b.of(it.key).is_none());
            .iter()
            .terms
            .vars
            if x.tag() == Tag::Rec || !self.b.in_a_type && tc.has_no_eta(y) {
            if yes {
            let (mark, missed) = (self.mark(), std::mem::take(&mut self.b.missed));
            let eta = std::mem::replace(&mut self.eta, true);
            let x = tc.m.force(x);
            let yes = self.apart(tc, |fit, tc| fit.binders(tc, cx, (p, t), at));
            let yes = self.fit(tc, cx, (x, y), At::Unknown);
            return by == label;
            return false;
            return false;
            return None;
            return self.fit(tc, cx, (f, t), at);
            return self.fit(tc, cx, (p, f), At::Unknown);
            return true;
            return true;
            self.back_to(mark);
            self.eta = eta;
            self.missed_in_a_record(tc, missed);
            yes
            }
            }
        && let Some(&label) = tc.m.terms.labels(labels).first()
        (tc.m.record_fields(ty)?.2 == labels).then_some(())?;
        // (`meta` covers the levels that are sought as blanks)
        for (x, y) in tc.m.parts(p).iter().zip(its) {
        if !(self.reads_by_eta(tc) && begins_as_an_expansion(tc, t)) {
        if !(self.reads_by_eta(tc) && self.shows_something(tc, p)) {
        if let Some(f) = tc.eta_short(p) {
        if let Some(f) = tc.eta_short(t) {
        if let View::Proj(_, by) = tc.m.view(record) {
        let before = self.b.terms.len();
        let closed = self.vars.levels.iter().all(|&it| it >= FIRST_BLANK)
        let its = tc.m.parts(t);
        let labels = tc.m.terms.labels(labels).iter();
        let may = matches!(tc.m.view(p), View::Lam(..)) && p.meta();
        let open = self
        let open = Vec::from_iter(open.map(|it| it.key));
        let Some(its) = self.projections(tc, t, p) else {
        let Some(ours) = self.projections(tc, p, t) else {
        let ty = (closed.then(|| tc.own_type(p))).flatten();
        let ty = tc.m.force(ty);
        let ty = tc.own_type(whole)?;
        let View::Rec(labels, _) = tc.m.view(record) else {
        let yes = self.all(tc, cx, ours.into_iter().zip(its.iter()));
        may && tc.own_type(t).and_then(|ty| tc.term_pi(ty)).is_some() && is_split(tc, cx, p) && {
        record = tc.m.force(fields.get(0));
        return false;
        self.b.shown_by_eta |= self.b.terms.len() > before && !is_split(tc, cx, p);
        self.b.shown_by_eta |= yes;
        self.eta && !self.b.without_eta && !self.vars.sides && tc.is_still_paid(Costly::ByEta)
        Some(labels.map(|&f| tc.m.proj(whole, f)).collect())
        tc.names_one_of(p, &open)
        true
        ty.is_some_and(|ty| tc.is_of(cx, t, ty) && tc.m.conv(cx.depth as usize, ty, p, t))
        yes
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
    !open.is_empty() && (open.iter()).all(|&b| blanks.clone().any(|&it| it == (b, For::Inner)))
    /// `λ x̄. f x̄` is `f`. A pattern in which nothing is sought fits a function that has its type and converts with it.
    /// `λ x̄. f x̄` is `f`. A λ into which a blank was split fits where the blank would: as a pair of binders with the expansion of the
    /// It is tried only at a record that may be an expansion.
    /// Of a stuck value whose type is a record type with the labels of this record: its projections.
    /// passed over where η may still make it equal: it is no record value, and, outside types, its type is neither data nor a variable's.
    /// place, and with η at records inside.
    /// The fields are read against the projections, if that may give a note; else the record fits unread. A field that does not fit is
    /// The record names a variable that has no note yet.
    false
    fn projections(&mut self, tc: &mut Tc, whole: Val, record: Val) -> Option<Vec<Val>> {
    fn reads_by_eta(&self, tc: &mut Tc) -> bool {
    fn shows_something(&mut self, tc: &mut Tc, p: Val) -> bool {
    let blanks = tc.opened.iter().flat_map(|it| &it.1.blanks);
    let mut open = Vec::new();
    let Some(t) = v.meta().then(|| tc.reading(cx, v)).flatten() else {
    pub fn function_at_a_stuck(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
    pub fn record_at_a_stuck(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
    pub fn stuck_at_a_function(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
    pub fn stuck_at_a_record(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
    tc.m.open_blanks_of(t, &mut open);
    while let View::Rec(labels, fields) = tc.m.view(record)
    {
    }
    }
    }
    }
    }
    }
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! η at functions and records.
/// A record or λ that a comparison has made of an entry's blank: all that is open in it are parts of that whole.
/// The first field, through records that stand there, is a projection by its own label.
fn begins_as_an_expansion(tc: &mut Tc, mut record: Val) -> bool {
fn is_split(tc: &mut Tc, cx: Cx, v: Val) -> bool {
impl Fit<'_> {
use antt_tree::call::For;
use antt_values::{Cx, FIRST_BLANK, Tag, Val, View};
use crate::tc::Tc;
use super::Costly;
use super::fit::{At, Fit};
}
}
}
