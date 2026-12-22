




                    && self.fit(tc, cx, operand(3), At::Unknown)
                    && self.lines(tc, cx, (xs.get(2), ys.get(2)), xs.get(0))
                    (a, x) => a == x,
                    (Some(a), Some(x)) => self.fit(tc, cx, (a, x), At::End(p, t, r.get(0))),
                .all(|r| match (tc.m.on_a_face(p, r), tc.m.on_a_face(t, r)) {
                .into_iter()
                dimensions(0, 2)
                })
            && [zero, one]
            ..Binds::default()
            // (between two sides a form fits itself too, but is read for the variables that it shows)
            _ => false,
            _ if p == t && !self.vars.sides => true,
            fit.eta = eta;
            fit.fit(tc, inner, between, At::Unknown)
            fit.under.as_mut().expect("a second reading").tests = true;
            give_up_at: self.b.give_up_at,
            Kind::Cap => dimensions(1, 3) && self.fit(tc, cx, operand(0), At::Unknown),
            Kind::OutS => self.fit(tc, cx, operand(0), At::Unknown),
            Kind::Rigid => return tc.m.aux(p) == tc.m.aux(t) && self.levels(tc, p, t),
            Kind::StuckCoe | Kind::StuckTCoe => {
            Kind::Var => return tc.m.aux(p) == tc.m.aux(t),
            Kind::VProj => dimensions(1, 2) && self.fit(tc, cx, operand(0), At::Unknown),
            levels: self.b.levels.clone(),
            return false;
            return false;
            terms: self.b.terms.clone(),
            without_eta: self.b.without_eta,
            }
        if !self.fit(tc, cx, sources, At::Unknown) {
        if kind != tc.m.kind(t) {
        let ((.., misfit), yes) = beneath(tc, base, self.vars, &notes, read);
        let (between, eta) = (at(tc, z), self.eta);
        let (inner, z) = tc.m.assume(cx, Val::INTERVAL);
        let (kind, xs, ys) = (tc.m.kind(p), tc.m.parts(p), tc.m.parts(t));
        let (ty, its) = (tc.m.family(p, zero), tc.m.family(t, zero));
        let [zero, one] = [Val::ZERO, Val::ONE].map(|r| tc.m.raw([r]));
        let at = |tc: &mut Tc, r| (tc.m.app(p, r), tc.m.app(t, r));
        let base = self.outside(cx);
        let dimensions = |from, to| (from..to).all(|k| xs.get(k) == ys.get(k));
        let notes = Binds {
        let operand = |k| (xs.get(k), ys.get(k));
        let read = |fit: &mut Fit, tc: &mut Tc| {
        let sources = at(tc, from);
        let yes = match kind {
        self.fit(tc, cx, (ty, its), At::Unknown)
        yes && !misfit
        yes || p == t
        }
        }
        };
        };
        };
    /// Coercions, `cap`, `vproj` and `out_s` go by their dimensions and by the value on which they are stuck, and coercions by their lines too,
    /// since equal ones need not be one node. Any other form fits itself alone. The parts are numbered as in [`Kind`].
    /// since nothing else tells two lines with equal ends apart; no term is noted there.
    /// The families of two coercions. Their source types give notes. At a new dimension they are read in full and with no leniency,
    /// Two extension types of one dimension go by their families at 0, then by their ends, which both have or both lack.
    fn lines(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), from: Val) -> bool {
    pub fn paths(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
    pub fn same_head(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Path types, and the heads of stuck values, among them the forms of the cube.
impl Fit<'_> {
use antt_values::{Cx, Kind, Val};
use crate::tc::Tc;
use super::Binds;
use super::fit::{At, Fit};
use super::under::beneath;
}
