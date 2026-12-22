














                        return true;
                    break;
                    if !fired.is_some_and(|it| has_fired && it.asked() && computes(tc, t)) {
                    let (next, late) = (stage(tc), replace(&mut self.b.late, true));
                    let has_fired = !self.b.in_a_type && self.has_fired(tc, mark);
                    let next = tc.unfolding(next);
                    let yes = self.fit(tc, cx, (next, t), at);
                    return false;
                    return yes;
                    self.b.late = late;
                    self.back_to(mark);
                    }
                && is_a_stage
                && let Some(fit) = self.results_fit(tc, cx, p, t)
                && let stage = fit.then(|| stage(tc))
                && like(tc, (d, None), t, 0).is_some()
                && stage.is_none_or(|it| self.is_plainly_closed(tc, it))
                ahead = shared(tc, &ours, t);
                break ours;
                if both.is_none() && its.end.is_some() {
                if both.is_some_and(|both| self.pair(tc, cx, both)) {
                if self.is_over(tc) {
                j = next + 1;
                k = next.copied().unwrap_or(ours.calls.len());
                let both = (!self.b.by_normal_forms).then(|| (stage(tc), whole(tc, t, &its, next)));
                let next = ahead.get(ahead.partition_point(|&it| it < k));
                return fit;
                self.followed = t;
                }
                }
                }
            && self.frames(tc, cx, (&p, 0), (&t, 0))
            && self.levels(tc, p.head, t.head)
            // (the first unfolding of a match is mostly the last, and costs less than a look at the results)
            _ => None,
            head = tc.m.below(head);
            if by_results
            if is_a_stage {
            if k == 2 && is_a_stage {
            if k >= ours.calls.len() {
            if let Some(ahead) = &ahead {
            k += 1;
            let &(d, n, j) = by_name.get(from)?;
            let (is_a_stage, (d, n)) = (self.is_a_stage(tc, ours.calls[k].0), ours.name(tc, k));
            let (mark, mut j, mut known) = (self.mark(), 0, None);
            let by_name = its.by_name.get_or_init(|| by_name(tc, &its));
            let by_results = k > 0 && replace(&mut self.has_unfolded, true);
            let from = by_name.partition_point(|&it| it < (d, n.unwrap_or(0), j));
            let mut stage = |tc: &mut Tc| *known.get_or_insert_with(|| whole(tc, p, &ours, k));
            let ours = tc.way(p, k + 1);
            let whole = |tc: &mut Tc, v, way: &Way, k| if k == 0 { v } else { tc.whole_at(way, k) };
            return false;
            return is((d, n)).then_some((its, j));
            return self.as_written(tc, cx, p, t);
            return Some((its, j));
            return true;
            self.b.missed.projected = missed;
            self.back_to(mark);
            tag => tag == Tag::Con0 || Machine::is_literal(v),
            Tag::Var => !tc.key_of(head).is_some_and(sought),
            View::Call(d, ..) | View::Rigid(d, ..) => Some(d),
            while is_a_stage && let Some((its, next)) = like(tc, (d, Some(n)), t, j) {
            {
            }
            }
            }
            }
            }
            }
        (!its.stuck() || tc.has_no_eta(its)).then_some(())?;
        (mark.terms..self.b.terms.len()).any(|k| tc.has_fields(self.b.terms[k].1))
        if !tc.locals.contains(&d) {
        if !yes {
        if is(its.name(tc, j)) {
        if its.end.is_some() {
        if self.vars.sides {
        is && !self.b.opens_wheres.0
        j += 1;
        let (mark, missed) = (self.mark(), self.b.missed.projected);
        let (mut k, mut ahead, fired) = (0, None, self.fired);
        let (Some(p), Some(t)) = (tc.spine(p), tc.spine(t)) else {
        let around = self.came_by.replace(ours);
        let d = DefId(tc.m.aux(call));
        let end = ours.end.expect("the end of a way");
        let is = tc.made(d) == Made::Where;
        let its = tc.called(t).or_else(|| named(tc, t));
        let its = tc.m.force(t);
        let its = tc.way(t, j + 1);
        let mut head = v;
        let named = |tc: &mut Tc, v| match tc.spine(v).map(|it| tc.m.view(it.head))? {
        let ours = loop {
        let ours = tc.m.force(p);
        let sought = |key| self.vars.of(key).is_some();
        let yes = self.arguments(tc, cx, p, t);
        let yes = self.fit(tc, cx, (end, t), at);
        match head.tag() {
        named(tc, p) == its && self.arguments(tc, cx, p, t)
        p.frames.len() == t.frames.len()
        self.b.opens_wheres.1 |= is;
        self.came_by = around;
        self.has_no_parts(tc, its).then_some(())?;
        self.has_no_parts(tc, ours).then_some(())?;
        Some(self.fit(tc, cx, (ours, its), At::Unknown))
        while let View::Proj(..) = tc.m.view(head) {
        yes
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
    (d, n): (u32, Option<usize>),
    (ours.end.is_some() && its.end.is_some() && ours.calls.len() > 4 * few).then_some(())?;
    /// A literal, a bare constructor, or a variable or field of one.
    /// Between two sides a call fits the same call alone.
    /// By normal forms no pair is read. Where a clause has fired, the fit is set aside for a late match from the next stage.
    /// If both compute to results without parts, at a type without η, whether these fit. That decides: the stages that are left are paired only for their notes.
    /// Of the declaration's own definitions only `where` functions are stages, unless the caller has them unfolded.
    /// One of the notes since the mark is a constructor with fields.
    /// The levels and frames of two calls of one definition.
    /// The pattern has a folded call at its head. Pairs of calls rank by the pattern's stage, then by the place's, and head forms come last.
    /// The same. If they do not fit, their notes are taken back, and so is a miss.
    all
    all.sort_unstable();
    all.sort_unstable();
    defs.dedup();
    defs.extend(tc.locals.iter().map(|it| it.0));
    defs.sort_unstable();
    fn arguments(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
    fn has_fired(&mut self, tc: &mut Tc, mark: Mark) -> bool {
    fn has_no_parts(&self, tc: &mut Tc, v: Val) -> bool {
    fn is_a_stage(&mut self, tc: &mut Tc, call: Val) -> bool {
    fn pair(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val)) -> bool {
    fn results_fit(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> Option<bool> {
    let by_name = ours.by_name.get_or_init(|| by_name(tc, ours));
    let each = |j| (way.name(tc, j), j);
    let few = its.calls.len() + tc.locals.len();
    let from = |d| by_name.partition_point(|it| it.0 < d);
    let is = |it: (u32, usize)| it.0 == d && n.is_none_or(|n| n == it.1);
    let its = tc.way(t, 0);
    let mut all = Vec::from_iter((0..way.calls.len()).map(each).map(|((d, n), j)| (d, n, j)));
    let mut all = Vec::from_iter(named.map(|it| it.2));
    let mut defs = Vec::from_iter(its.calls.iter().map(|it| tc.m.aux(it.0)));
    let named = defs.iter().flat_map(|&d| &by_name[from(d)..from(d + 1)]);
    loop {
    mut j: usize,
    pub fn as_written(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
    pub fn calls(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
    Some(all)
    t: Val,
    tc.m.holds_beside(size_of_val(&all[..]));
    tc.within(TO_COMPUTE, |tc| tc.m.force(t)).is_some()
    tc: &mut Tc,
    }
    }
    }
    }
    }
    }
    }
    }
    }
) -> Option<(Rc<Way>, usize)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A call in the pattern, held against the calls through which the place unfolds.
/// At the others there is nothing to do, and a walk over them would be paid by no step.
/// Of a whole way that is much longer than the place's: the calls, in order, whose definitions the place passes through too or that are local.
/// The calls of a whole way, in the order of their names.
/// The first call of the place, from number `j` on, that has this definition, and this number of frames if one is given. The place is unfolded no further.
/// The steps in which a place has to compute, for a fit at what has fired.
/// Within the steps that a fit at what has fired may take.
const TO_COMPUTE: u64 = 100_000;
fn by_name(tc: &mut Tc, way: &Way) -> Vec<(u32, usize, usize)> {
fn computes(tc: &mut Tc, t: Val) -> bool {
fn like(
fn shared(tc: &mut Tc, ours: &Way, t: Val) -> Option<Vec<usize>> {
impl Fit<'_> {
use antt_values::{Cx, DefId, Machine, Tag, Val, View};
use crate::calls::Made;
use crate::tc::Tc;
use std::mem::replace;
use std::rc::Rc;
use super::fit::{At, Fit, Mark};
use super::Way;
}
}
}
}
}
