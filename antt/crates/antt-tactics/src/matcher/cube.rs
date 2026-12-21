// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Path types, and the heads of stuck values, among them the forms of the cube.

use super::Binds;
use super::fit::{At, Fit};
use super::under::beneath;
use crate::tc::Tc;
use antt_values::{Cx, Kind, Val};

impl Fit<'_> {
    /// Two extension types of one dimension go by their families at 0, then by their ends, which both have or both lack.
    pub fn paths(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        let [zero, one] = [Val::ZERO, Val::ONE].map(|r| tc.m.raw([r]));
        let (ty, its) = (tc.m.family(p, zero), tc.m.family(t, zero));
        self.fit(tc, cx, (ty, its), At::Unknown)
            && [zero, one]
                .into_iter()
                .all(|r| match (tc.m.on_a_face(p, r), tc.m.on_a_face(t, r)) {
                    (Some(a), Some(x)) => self.fit(tc, cx, (a, x), At::End(p, t, r.get(0))),
                    (a, x) => a == x,
                })
    }

    /// Coercions, `cap`, `vproj` and `out_s` go by their dimensions and by the value on which they are stuck, and coercions by their lines too,
    /// since equal ones need not be one node. Any other form fits itself alone. The parts are numbered as in [`Kind`].
    pub fn same_head(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        let (kind, xs, ys) = (tc.m.kind(p), tc.m.parts(p), tc.m.parts(t));
        if kind != tc.m.kind(t) {
            return false;
        }
        let dimensions = |from, to| (from..to).all(|k| xs.get(k) == ys.get(k));
        let operand = |k| (xs.get(k), ys.get(k));
        let yes = match kind {
            Kind::Var => return tc.m.aux(p) == tc.m.aux(t),
            Kind::Rigid => return tc.m.aux(p) == tc.m.aux(t) && self.levels(tc, p, t),
            // (between two sides a form fits itself too, but is read for the variables that it shows)
            _ if p == t && !self.vars.sides => true,
            Kind::StuckCoe | Kind::StuckTCoe => {
