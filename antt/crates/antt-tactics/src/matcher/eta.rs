// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! η at functions and records.

use super::Costly;
use super::fit::{At, Fit};
use crate::tc::Tc;
use antt_tree::call::For;
use antt_values::{Cx, FIRST_BLANK, Tag, Val, View};

impl Fit<'_> {
    /// `λ x̄. f x̄` is `f`. A pattern in which nothing is sought fits a function that has its type and converts with it.
    pub fn stuck_at_a_function(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        if let Some(f) = tc.eta_short(t) {
            return self.fit(tc, cx, (p, f), At::Unknown);
        }
        // (`meta` covers the levels that are sought as blanks)
        let closed = self.vars.levels.iter().all(|&it| it >= FIRST_BLANK)
            && !p.meta()
            && !tc.names_a_rigid(p);
        let ty = (closed.then(|| tc.own_type(p))).flatten();
        ty.is_some_and(|ty| tc.is_of(cx, t, ty) && tc.m.conv(cx.depth as usize, ty, p, t))
    }

    /// `λ x̄. f x̄` is `f`. A λ into which a blank was split fits where the blank would: as a pair of binders with the expansion of the
    /// place, and with η at records inside.
    pub fn function_at_a_stuck(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
        if let Some(f) = tc.eta_short(p) {
            return self.fit(tc, cx, (f, t), at);
        }
        let may = matches!(tc.m.view(p), View::Lam(..)) && p.meta();
        may && tc.own_type(t).and_then(|ty| tc.term_pi(ty)).is_some() && is_split(tc, cx, p) && {
            let eta = std::mem::replace(&mut self.eta, true);
            let yes = self.apart(tc, |fit, tc| fit.binders(tc, cx, (p, t), at));
            self.eta = eta;
            yes
        }
    }

    fn reads_by_eta(&self, tc: &mut Tc) -> bool {
        self.eta && !self.b.without_eta && !self.vars.sides && tc.is_still_paid(Costly::ByEta)
    }

    /// Of a stuck value whose type is a record type with the labels of this record: its projections.
    fn projections(&mut self, tc: &mut Tc, whole: Val, record: Val) -> Option<Vec<Val>> {
        let View::Rec(labels, _) = tc.m.view(record) else {
            return None;
        };
        let ty = tc.own_type(whole)?;
        let ty = tc.m.force(ty);
        (tc.m.record_fields(ty)?.2 == labels).then_some(())?;
        let labels = tc.m.terms.labels(labels).iter();
        Some(labels.map(|&f| tc.m.proj(whole, f)).collect())
    }

    /// The fields are read against the projections, if that may give a note; else the record fits unread. A field that does not fit is
    /// passed over where η may still make it equal: it is no record value, and, outside types, its type is neither data nor a variable's.
    pub fn record_at_a_stuck(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        if !(self.reads_by_eta(tc) && self.shows_something(tc, p)) {
            return true;
        }
        let Some(its) = self.projections(tc, t, p) else {
            return true;
        };
        let before = self.b.terms.len();
