// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Paths between terms that are alike, where types move with the parts.
//!
//! Such a path is one term under a dimension, in which each pair of parts that differ is led along one path wherever it stands.
//! The typing rules judge it before it is used.

use super::facts::From;
use super::proof::{Of, P, Pf, V};
use super::read::quoted;
use super::terms::{Head, N};
use super::trail::kept;
use super::trail::{Flag, Once, Table, undone};
use super::{Search, Try};
use antt_values::value::OPEN;
use antt_values::{Cx, Map, Name, Node, Set, Tag, Tm, Val, View};
use std::rc::Rc;

/// How many pairs one plan may compare, and how many terms of a class may stand in for a part.
const PAIRS: usize = 400;
const STAND_INS: usize = 8;
/// The steps for writing and checking one line.
const A_CHECK: u64 = 5_000;

undone! {
    pub struct Lines {
        /// plans that were checked, by their ends and paths
        tried: Once<(N, N, bool, Vec<(N, N)>)>,
        /// for a term that computes, but maybe to another type: the form that its first part has
        moving: Table<N, N>,
        pub some_move: Flag,
        carried: Once<N>,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// whether two terms have one type
    one_type: Map<(N, N), bool>,
    /// by a term, the match or projection on which it stands, and the form for which that waits
    carried: Map<(N, N, N), Carried>,
}

/// What comes of a term once the form on which it waits is known.
#[derive(Clone)]
enum Carried {
    /// a line, as `Pf::Line` has it, and its end
    Stays(Tm, u32, Rc<[V]>, N),
    /// Its type moves; it comes to this term.
    Moves(Option<N>),
    /// What it comes to names the path, which needs a variable of the case.
    ByAName,
    Not,
}

enum Step {
    At(N),
    /// the path of this number
    Path(usize),
    /// the term's head over these steps
    Over(N, Vec<usize>),
    Field(usize, Name),
}

#[derive(Default)]
struct Plan {
    /// two terms that are the same go by their path, even if their parts would lead them
    directly: bool,
    steps: Vec<Step>,
    paths: Vec<(N, N)>,
    known: Map<(N, N), Option<usize>>,
    /// a part was led from, or to, another term of its class
    stood_in: bool,
}

impl Plan {
    fn step(&mut self, it: Step) -> Option<usize> {
        self.steps.push(it);
        Some(self.steps.len() - 1)
    }
}

impl Search<'_, '_, '_> {
    /// For two terms that are alike: a well-typed path between them, or between two terms that differ from them by parts that are
    /// the same.
    pub fn a_line(&mut self, a: N, b: N) -> Try<Option<P>> {
        if !self.of_one_type(a, b) {
            return Ok(None);
        } else if let Some(path) = self.by_their_calls(a, b) {
            return Ok(Some(path));
        } else if self.convert(a, b, false) {
            return Ok(Some(self.converts(a, b)));
        }
        for directly in [false, true] {
            let mut plan = Plan {
                directly,
                ..Plan::default()
            };
            if let Some(top) = self.led_by_parts(&mut plan, a, b)
                && (self.lines.tried).insert((a, b, plan.stood_in, plan.paths.clone()))
            {
                self.has_steps()?;
                let work = |s: &mut Self| s.checked(&plan, top, a, b);
                let found = self.on_a_check(work).flatten();
                if found.is_some() {
                    return Ok(found);
                }
            }
        }
        Ok(None)
    }

    /// Two calls of one definition whose arguments are the same need no check, if no type depends on those that differ.
    fn by_their_calls(&mut self, a: N, b: N) -> Option<P> {
        let [x, y] = [a, b].map(|n| self.shown(n));
        let (View::Call(d, _, xs), View::Call(e, _, ys)) = (self.view(x), self.view(y)) else {
            return None;
        };
        let m = &mut *self.tc.m;
        (d == e && xs.len() == ys.len() && !m.is_operation(x) && m.levels_at(x) == m.levels_at(y))
            .then_some(())?;
        let [x, y] = self.on_a_check(|s| [x, y].map(|it| s.call_as_written(it)))?;
        let (mut fronts, mut at) = (Vec::new(), (x, y));
        while at.0 != at.1 {
            let [u, v] = [at.0, at.1].map(|n| self.kid(n, 1));
            let joined = self.is_added(u) && self.is_added(v) && self.same(u, v);
            (u == v || joined && !self.is_leaned_on(at.0, 1)).then_some(())?;
            fronts.push((at, (u != v).then(|| self.explain(u, v))));
            at = (self.kid(at.0, 0), self.kid(at.1, 0));
        }
        let mut path = None;
        for ((u, v), argument) in fronts.into_iter().rev() {
            let parts = (path.map(|p| (0, p)).into_iter()).chain(argument.map(|p| (1, p)));
            path = Some(self.pf(Pf::Along(u, parts.collect(), v), Of::Path(u, v)));
        }
        Some(self.as_path(path?, a, b))
    }

    fn on_a_check<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let brought = self.terms.brought;
        let done = self.unless_deep(|s| s.at_a_look(A_CHECK, work));
        self.terms.brought = brought;
        done?
    }

    fn of_one_type(&mut self, a: N, b: N) -> bool {
        kept!(self.of_lines.one_type, (a, b), {
            let (x, y) = (self.type_of(a), self.type_of(b));
            self.one_type(x, y)
        })
    }

    fn plan(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        self.descend();
        // (two writings of its type do not move a value)
        let written = self.head(x) == self.head(y) && self.fields(x) == self.fields(y);
        if x == y || written && self.of_one_type(x, y) {
            return plan.step(Step::At(x));
        } else if let Some(&known) = plan.known.get(&(x, y)) {
            return known;
        } else if plan.known.len() > PAIRS {
            return None;
        }
        plan.known.insert((x, y), None);
        let same = self.same(x, y);
        let led = (!(same && plan.directly)).then(|| self.led_by_parts(plan, x, y));
        let codes = [x, y].map(|n| matches!(self.head(n), Head::Code(..) | Head::Unknown(_)));
        let it = led.flatten().or_else(|| match same {
            // (two writings of a code need no path)
            true if codes == [true; 2] && self.convert(x, y, false) => plan.step(Step::At(x)),
            true => {
                plan.paths.push((x, y));
                plan.step(Step::Path(plan.paths.len() - 1))
            }
            false => self.by_others(plan, x, y),
        });
        plan.known.insert((x, y), it);
        it
    }

    fn led_by_parts(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        if self.congruent(x, y) && !self.kids(x).is_empty() {
            let both = self.side_by_side(x, y);
            let each = both.into_iter().map(|(u, v)| self.plan(plan, u, v));
            if let Some(all) = each.collect() {
                return plan.step(Step::Over(x, all));
            }
        }
        for (of, label) in self.records_of(x) {
            for (other, its) in self.records_of(y) {
                if label == its
                    && of != other
                    && self.alike(of, other)
                    && let Some(whole) = self.plan_whole(plan, of, other)
                {
                    return plan.step(Step::Field(whole, label));
                }
            }
        }
        None
    }

    /// Two records of which a field is wanted go by their own path, if they have one.
    fn plan_whole(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        let outer = std::mem::replace(&mut plan.directly, true);
        let it = self.plan(plan, x, y);
        plan.directly = outer;
        it
    }

    /// The terms of which it is a field.
    fn records_of(&mut self, x: N) -> Vec<(N, Name)> {
        let mut all = Vec::new();
        if let Head::Proj(label) = self.head(x) {
            all.push((self.kid(x, 0), label));
        }
        for it in self.users_of(x) {
            if let Head::Rec(labels) = self.head(it) {
                let fields = self.fields(it).iter().zip(self.tc.m.terms.labels(labels));
                all.extend(fields.filter(|f| *f.0 == x).map(|f| (it, *f.1)));
            }
        }
        self.toil(all.len() as u64);
        all.truncate(STAND_INS);
        all
    }

    fn by_others(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        let [us, vs] = [x, y].map(|it| self.class(it));
        for &u in us.iter().take(STAND_INS) {
            for &v in vs.iter().take(STAND_INS).filter(|&&v| (u, v) != (x, y)) {
                self.toil(1);
                if let Some(it) = self.led_by_parts(plan, u, v) {
                    plan.stood_in = true;
                    return Some(it);
                }
            }
        }
        None
    }

    fn checked(&mut self, plan: &Plan, top: usize, a: N, b: N) -> Option<P> {
        let (mut cx, mut paths) = (self.cx, Vec::new());
        for &(x, y) in &plan.paths {
            let it = self.equation(x, y);
            let path;
            (cx, path) = self.tc.m.assume_so(cx, self.ty(it), false);
            paths.push(path);
        }
        let (under, i) = self.tc.m.assume(cx, Val::INTERVAL);
        let mut values = Vec::<Val>::new();
        for step in &plan.steps[..=top] {
            values.push(match step {
                Step::At(n) => self.shown(*n),
                Step::Path(k) => self.tc.m.ext_at(paths[*k], &[i]),
                Step::Over(n, parts) => {
                    let parts = Vec::from_iter(parts.iter().map(|&k| values[k]));
                    self.rebuilt(*n, &parts)
                }
                Step::Field(k, label) => self.tc.m.proj(values[*k], *label),
            });
        }
        let ty = self.type_of(a);
        let body = quoted(self.tc.m, under, values[top], ty)?;
        self.tc.check(under, body, ty).ok()?;
        let mut ends = [a, b];
        for (end, r) in ends.iter_mut().zip([Val::ZERO, Val::ONE]) {
            let at = self.tc.m.eval_with(cx.env, &[r], body);
            let shown = self.shown(*end);
            if !self.tc.m.conv(cx.depth as usize, ty, at, shown) {
                plan.stood_in.then_some(())?;
                *end = self.read_from(&[*end], at, ty);
