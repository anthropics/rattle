





























                        .unwrap_or_else(|| self.carried_along(n, on, local, &frames));
                        false => parts[1],
                        let (x, ty) = self.moved_along(under, parts[1], dom)?;
                        moved.push([x, ty]);
                        parts[1] = self.tc.m.eval_in(under.env, x);
                        parts[1] = with_it;
                        return Some(Carried::ByAName);
                        self.add(end);
                        self.join_alike(n, end);
                        self.pf(Pf::Line(body, depth, named, paths.into()), Of::Path(n, end));
                        true => self.with_put(self.kid(it, 1), &mut put),
                        with_it != parts[1] || self.form(self.kid(it, 1)) == Some(self.kid(it, 1));
                    && let Some(whole) = self.plan_whole(plan, of, other)
                    && of != other
                    && self.alike(of, other)
                    (ty.tag() == Tag::Data && m.aux(ty) == m.aux(cases)).then_some(())?;
                    .then_some(())?;
                    if let Some(end) = end {
                    if may && self.tc.check(under, written, dom).is_ok() {
                    it
                    let (own, params) = (m.parts(cases), m.params(ty));
                    let (ty, cases) = (m.force(ty), m.elim_part(cases, None));
                    let cases = m.like(cases, own.to(2).iter().chain(params.iter()).chain(rest));
                    let cases = match all {
                    let it = (self.on_a_check(work).flatten())
                    let local = self.tc.m.assume_so(self.cx, self.ty(says), false);
                    let m = &mut *self.tc.m;
                    let may =
                    let parts = Vec::from_iter(parts.iter().map(|&k| values[k]));
                    let path =
                    let rest = own.from(2 + params.len()).iter();
                    let waits = |&it: &N| self.kid(it, 0) == n && self.is_seen(it);
                    let with_it = self.with_put(self.kid(it, 1), &mut put);
                    let work = |s: &mut Self| s.put_everywhere(n, (subject, form), local);
                    let written = quoted(self.tc.m, under, with_it, dom)?;
                    m.elim(sort, cases, m.indices(ty), at)
                    plan.stood_in = true;
                    return Ok(found);
                    return plan.step(Step::Field(whole, label));
                    return Some(it);
                    self.carried_along(n, on, (self.cx, named), &frames),
                    self.join(path);
                    self.of_lines.carried.insert((n, on, form), it.clone());
                    self.rebuilt(*n, &parts)
                    self.see(end);
                    todo.extend(self.users_of(n).filter(waits));
                    Vec::new(),
                    }
                    }
                    } else if cx.depth > self.cx.depth {
                    } else {
                    };
                && (self.lines.tried).insert((a, b, plan.stood_in, plan.paths.clone()))
                (!waits).then(|| self.read_from(&[n], end, now)),
                (it, paths) = (
                (self.of_lines.carried.get(&(n, on, form)).cloned()).unwrap_or_else(|| {
                );
                *end = self.read_from(&[*end], at, ty);
                ..Plan::default()
                // (a text may hold a subject that is no variable without showing it)
                // (its parameters and indices are those of what it now takes apart)
                _ => self.rebuilt(it, &parts),
                _ => {}
                all.extend(fields.filter(|f| *f.0 == x).map(|f| (it, *f.1)));
                Carried::Moves(end) => {
                Carried::Stays(body, depth, named, end) => {
                continue;
                directly,
                false => self.shown(n),
                Head::Elim(sort) if it != on => {
                hidden |= own.contains(&x);
                if found.is_some() {
                if label == its
                if let Some(it) = self.led_by_parts(plan, u, v) {
                if was == Val::NONE || !self.tc.m.conv_ty(under.depth as usize, dom, was) {
                its.is_none_or(|it| self.with_put(it, &mut put) == self.shown(it))
                let (dom, was) = (self.tc.term_pi(ty)?.0, self.type_of(self.kid(it, 1)));
                let fields = self.fields(it).iter().zip(self.tc.m.terms.labels(labels));
                let found = self.on_a_check(work).flatten();
                let its = may.then(|| self.read_from(&[x], ty, Val::NONE));
                let may = closed || ty.flags() & OPEN != 0;
                let named = self.as_value(path, self.ty(says));
                let ty = self.type_of(x).some()?;
                let v = self.with_put(it, put);
                let work = |s: &mut Self| s.checked(&plan, top, a, b);
                moves |= v != self.shown(it);
                plan.paths.push((x, y));
                plan.step(Step::Path(plan.paths.len() - 1))
                plan.stood_in.then_some(())?;
                return plan.step(Step::Over(x, all));
                self.has_steps()?;
                self.toil(1);
                Step::At(n) => self.shown(*n),
                Step::Field(k, label) => self.tc.m.proj(values[*k], *label),
                Step::Over(n, parts) => {
                Step::Path(k) => self.tc.m.ext_at(paths[*k], &[i]),
                todo.extend(self.kids(n));
                true => self.rebuilt(n, &parts),
                v
                {
                }
                }
                }
                }
                }
                }
                }
                }
                });
            (cx, path) = self.tc.m.assume_so(cx, self.ty(it), false);
            (self.tc.m.conv(cx.depth as usize, ty, start, shown)).then_some(())?;
            (u == v || joined && !self.is_leaned_on(at.0, 1)).then_some(())?;
            ));
            .then_some(())?;
            // (two writings of a code need no path)
            _ = self.know(says, by, From::Case);
            all.push((self.kid(x, 0), label));
            at = (self.kid(at.0, 0), self.kid(at.1, 0));
            at = match self.head(it) {
            body,
            body,
            else {
            end,
            end,
            false => self.by_others(plan, x, y),
            for &v in vs.iter().take(STAND_INS).filter(|&&v| (u, v) != (x, y)) {
            for (other, its) in self.records_of(y) {
            frames.push(n);
            fronts.push((at, (u != v).then(|| self.explain(u, v))));
            if !self.tc.m.conv(cx.depth as usize, ty, at, shown) {
            if all.insert(n) {
            if let Carried::ByAName = it {
            if let Head::Rec(labels) = self.head(it) {
            if let Some(all) = each.collect() {
            if let Some(top) = self.led_by_parts(&mut plan, a, b)
            if named || matches!(self.head(x), Head::Var(..) | Head::Unread(_)) {
            if self.head(it) == Head::App {
            let (kids, mut moves) = (self.kids(n).to_vec(), false);
            let (path, says) = (self.explain(subject, form), self.equation(subject, form));
            let (says, by) = (self.stated(ty), self.val(x, ty));
            let (x, y) = (self.type_of(a), self.type_of(b));
            let [u, v] = [at.0, at.1].map(|n| self.kid(n, 1));
            let [x, ty] = both.map(|t| self.tc.m.eval_with(cx.env, &[Val::ONE], t));
            let at = self.tc.m.eval_with(cx.env, &[r], body);
            let both = self.side_by_side(x, y);
            let each = both.into_iter().map(|(u, v)| self.plan(plan, u, v));
            let form = *self.lines.moving.get(&on).expect("it moves");
            let it = self.equation(x, y);
            let joined = self.is_added(u) && self.is_added(v) && self.same(u, v);
            let mut it =
            let mut parts = Vec::from_iter(self.kids(it).iter().map(|&k| self.shown(k)));
            let mut paths = vec![path];
            let mut plan = Plan {
            let mut ways = [true, false].into_iter();
            let named = closed && matches!(self.head(x), Head::Const(..));
            let parts = (path.map(|p| (0, p)).into_iter()).chain(argument.map(|p| (1, p)));
            let parts = Vec::from_iter(kids.into_iter().map(|it| {
            let path;
            let shown = self.shown(*end);
            let shown = self.shown(n);
            let Some((on, frames)) = self.stands_on(n).filter(|_| self.lines.carried.insert(n))
            let start = self.tc.m.eval_with(cx.env, &[Val::ZERO], body);
            let subject = self.kid(on, 0);
            let ty = self.tc.m.type_of(at);
            match it {
            match moves {
            matches!(self.head(n), Head::App | Head::Proj(_) | Head::Elim(_)).then_some(())?;
            n = self.kid(n, 0);
            parts[0] = at;
            path = Some(self.pf(Pf::Along(u, parts.collect(), v), Of::Path(u, v)));
            paths.push(path);
            return known;
            return None;
            return None;
            return Ok(None);
            return Ok(Some(path));
            return Ok(Some(self.converts(a, b)));
            return plan.step(Step::At(x));
            return Some(Carried::Moves(
            return Some(Carried::Moves(None));
            return Some(Carried::Moves(None));
            return Some(Carried::Moves(Some(end)));
            self.all_parts_of(subject),
            self.bound_in(at).into(),
            self.bound_in(at).into(),
            self.cx.depth,
            self.cx.depth,
            self.has_steps()?;
            self.one_type(x, y)
            self.shown(subject).flags() & OPEN == 0,
            self.tc.check(under, body, ty).ok()?;
            self.tc.check(under, body, ty).ok()?;
            true => {
            true if codes == [true; 2] && self.convert(x, y, false) => plan.step(Step::At(x)),
            values.push(match step {
            ways.find_map(|all| s.carried_across(n, on, path, frames, all))
            {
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
            }));
            });
            };
            };
            };
        !matches!(self.head(n), Head::Proj(_)) && self.users_of(n).all(|it| self.kid(it, 0) == n)
        &mut self,
        &mut self,
        (cx, path): (Cx, Val),
        (cx, path): (Cx, Val),
        (d == e && xs.len() == ys.len() && !m.is_operation(x) && m.levels_at(x) == m.levels_at(y))
        (subject, form): (N, N),
        ))
        ))
        );
        // (two writings of its type do not move a value)
        /// for a term that computes, but maybe to another type: the form that its first part has
        /// plans that were checked, by their ends and paths
        all
        all
        all.truncate(STAND_INS);
        all: bool,
        carried: Once<N>,
        done?
        for &(x, y) in &plan.paths {
        for &it in [on].iter().chain(frames.iter().rev()) {
        for &u in us.iter().take(STAND_INS) {
        for ((u, v), argument) in fronts.into_iter().rev() {
        for (end, r) in ends.iter_mut().zip([Val::ZERO, Val::ONE]) {
        for (of, label) in self.records_of(x) {
        for both in moved {
        for directly in [false, true] {
        for it in self.users_of(x) {
        for step in &plan.steps[..=top] {
        for x in all.into_iter().filter(|&it| it != subject) {
        frames: &[N],
        if !self.of_one_type(a, b) {
        if !stays && self.only_waits(n) {
        if !stays {
        if hidden {
        if let Head::Proj(label) = self.head(x) {
        if now != self.shown(its) {
        if self.congruent(x, y) && !self.kids(x).is_empty() {
        if stays {
        if waits && head.tag() == Tag::Pi {
        if x == y || written && self.of_one_type(x, y) {
        it
        it
        kept!(put, n, {
        kept!(self.of_lines.one_type, (a, b), {
        let (mut at, mut moved) = (self.tc.m.ext_at(path, &[i]), Vec::new());
        let (mut cx, mut paths) = (self.cx, Vec::new());
        let (mut fronts, mut at) = (Vec::new(), (x, y));
        let (mut todo, mut all) = (vec![n], Set::default());
        let (own, closed) = (
        let (ty, head) = (self.type_of(n).some()?, self.type_head(n));
        let (ty, now) = (self.type_of(n), self.tc.m.type_of(at));
        let (under, i) = self.tc.m.assume(cx, Val::INTERVAL);
        let (under, i) = self.tc.m.assume(cx, Val::INTERVAL);
        let (under, i) = self.tc.m.assume(cx, Val::INTERVAL);
        let (View::Call(d, _, xs), View::Call(e, _, ys)) = (self.view(x), self.view(y)) else {
        let (x, line) = (quoted(m, under, x, start)?, m.shifted(ty, 1, 1));
        let [end, now] = [body, now].map(|t| self.tc.m.eval_with(cx.env, &[Val::ONE], t));
        let [us, vs] = [x, y].map(|it| self.class(it));
        let [x, y] = [a, b].map(|n| self.shown(n));
        let [x, y] = self.on_a_check(|s| [x, y].map(|it| s.call_as_written(it)))?;
        let [zero, i] = [Node::Zero, Node::Var(0)].map(|it| m.out().mk(it));
        let all = Vec::from_iter(put.sorted().into_iter().map(|it| *it.0));
        let at = self.with_put(n, &mut put);
        let body = quoted(self.tc.m, under, at, Val::NONE)?;
        let body = quoted(self.tc.m, under, at, Val::NONE)?;
        let body = quoted(self.tc.m, under, values[top], ty)?;
        let brought = self.terms.brought;
        let codes = [x, y].map(|n| matches!(self.head(n), Head::Code(..) | Head::Unknown(_)));
        let done = self.unless_deep(|s| s.at_a_look(A_CHECK, work));
        let end = self.read_from(&[n], end, now);
        let end = self.read_from(&[n], end, ty);
        let end = self.with_put(n, &mut put);
        let it = led.flatten().or_else(|| match same {
        let it = Pf::Line(body, self.cx.depth, named.into(), paths.into());
        let it = self.plan(plan, x, y);
        let its = self.read_from(&[n], ty, Val::NONE);
        let led = (!(same && plan.directly)).then(|| self.led_by_parts(plan, x, y));
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let mut all = Vec::new();
        let mut ends = [a, b];
        let mut frames = Vec::new();
        let mut hidden = self.how.means.careful || closed;
        let mut path = None;
        let mut put = Map::default();
        let mut put = Map::default();
        let mut todo = vec![n];
        let mut values = Vec::<Val>::new();
        let named = self.bound_in(value);
        let now = quoted(self.tc.m, under, now, Val::NONE)?;
        let now = self.with_put(its, &mut put);
        let outer = m.outer(under, under.depth - 1);
        let outer = std::mem::replace(&mut plan.directly, true);
        let paths = Vec::from_iter(plan.paths.iter().map(|&(x, y)| self.explain(x, y)));
        let same = self.same(x, y);
        let start = m.eval_with(outer.env, &[Val::ZERO], ty);
        let stays = self.tc.m.conv_ty(under.depth as usize, ty, now);
        let ty = quoted(m, under, ty, Val::NONE)?;
        let ty = self.type_of(a);
        let waits = self.only_waits(n);
        let work = |s: &mut Self| {
        let written = self.head(x) == self.head(y) && self.fields(x) == self.fields(y);
        moving: Table<N, N>,
        n: N,
        n: N,
        None
        None
        Ok(())
        Ok(None)
        on: N,
        plan.directly = outer;
        plan.known.insert((x, y), it);
        plan.known.insert((x, y), None);
        pub some_move: Flag,
        put.clear();
        put.insert(self.kid(on, 0), at);
        put.insert(subject, self.shown(form));
        put.insert(subject, self.tc.m.ext_at(path, &[i]));
        self.carry(n)
        self.descend();
        self.descend();
        self.lines.moving.insert(n, form);
        self.lines.some_move.0 = true;
        self.on_a_check(work).flatten().unwrap_or(Carried::Not)
        self.pf(it, Of::Path(a, b))
        self.steps.push(it);
        self.tc.check(under, body, ty).ok()?;
        self.terms.brought = brought;
        self.toil(all.len() as u64);
        self.toil(all.len() as u64);
        Some((m.out().mk(Node::Coe([zero, i, line, x])), ty))
        Some((n, frames))
        Some(Carried::Stays(
        Some(Carried::Stays(
        Some(self.as_path(path?, a, b))
        Some(self.line(body, values[top], &paths, ends))
        Some(self.steps.len() - 1)
        tried: Once<(N, N, bool, Vec<(N, N)>)>,
        while at.0 != at.1 {
        while let Some(n) = todo.pop() {
        while let Some(n) = todo.pop() {
        while self.lines.moving.get(&n).is_none() {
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
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(&known) = plan.known.get(&(x, y)) {
        } else if let Some(path) = self.by_their_calls(a, b) {
        } else if plan.known.len() > PAIRS {
        } else if self.convert(a, b, false) {
        })
        })
        });
        };
        };
    ) -> Option<Carried> {
    ) -> Option<Carried> {
    /// `all`: the cases of a match around move wherever they name the subject. None if the line is ill typed.
    /// `n` computes once `form` stands for its first part, but its type may move with that part.
    /// `path` is a variable of `cx`, which is the context in hand if the variable lasts. An argument whose type moves is moved along.
    /// a line, as `Pf::Line` has it, and its end
    /// a part was led from, or to, another term of its class
    /// As terms: `x`, which has the type `ty` at 0, moved to the dimension that `under` binds last; and `ty`.
    /// by a term, the match or projection on which it stands, and the form for which that waits
    /// Computes the terms that stand on a moving one, from the first whose type stays.
    /// For two terms that are alike: a well-typed path between them, or between two terms that differ from them by parts that are
    /// Its type moves; it comes to this term.
    /// Puts the path wherever the subject stands. That is well typed if the type of no variable names the subject.
    /// the path of this number
    /// the same.
    /// The term under `n` that may compute to another type, and the applications, projections and matches over it, outermost first.
    /// the term's head over these steps
    /// The terms of which it is a field.
    /// The value of the term, with what `put` has in place of its parts.
    /// Two calls of one definition whose arguments are the same need no check, if no type depends on those that differ.
    /// Two records of which a field is wanted go by their own path, if they have one.
    /// two terms that are the same go by their path, even if their parts would lead them
    /// What it comes to at another type is of no use: it is no projection, and is only applied, projected or matched.
    /// What it comes to names the path, which needs a variable of the case.
    /// whether two terms have one type
    At(N),
    ByAName,
    carried: Map<(N, N, N), Carried>,
    directly: bool,
    Field(usize, Name),
    fn all_parts_of(&mut self, n: N) -> Set<N> {
    fn by_others(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
    fn by_their_calls(&mut self, a: N, b: N) -> Option<P> {
    fn carried_across(
    fn carried_along(&mut self, n: N, on: N, path: (Cx, Val), frames: &[N]) -> Carried {
    fn checked(&mut self, plan: &Plan, top: usize, a: N, b: N) -> Option<P> {
    fn led_by_parts(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
    fn line(&mut self, body: Tm, value: Val, paths: &[P], [a, b]: [N; 2]) -> P {
    fn moved_along(&mut self, under: Cx, x: Val, ty: Val) -> Option<(Tm, Tm)> {
    fn of_one_type(&mut self, a: N, b: N) -> bool {
    fn on_a_check<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    fn only_waits(&self, n: N) -> bool {
    fn plan(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
    fn plan_whole(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
    fn put_everywhere(
    fn records_of(&mut self, x: N) -> Vec<(N, Name)> {
    fn stands_on(&self, mut n: N) -> Option<(N, Vec<N>)> {
    fn step(&mut self, it: Step) -> Option<usize> {
    fn with_put(&mut self, n: N, put: &mut Map<N, Val>) -> Val {
    known: Map<(N, N), Option<usize>>,
    Moves(Option<N>),
    Not,
    one_type: Map<(N, N), bool>,
    Over(N, Vec<usize>),
    Path(usize),
    paths: Vec<(N, N)>,
    pub fn a_line(&mut self, a: N, b: N) -> Try<Option<P>> {
    pub fn carry(&mut self, n: N) -> Try {
    pub fn computes_across(&mut self, n: N, form: N) -> Try {
    pub struct Lines {
    Stays(Tm, u32, Rc<[V]>, N),
    steps: Vec<Step>,
    stood_in: bool,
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
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Paths between terms that are alike, where types move with the parts.
//! Such a path is one term under a dimension, in which each pair of parts that differ is led along one path wherever it stands.
//! The typing rules judge it before it is used.
/// How many pairs one plan may compare, and how many terms of a class may stand in for a part.
/// The steps for writing and checking one line.
/// What comes of a term once the form on which it waits is known.
/// What lasts for the search.
const A_CHECK: u64 = 5_000;
const PAIRS: usize = 400;
const STAND_INS: usize = 8;
enum Carried {
enum Step {
impl Plan {
impl Search<'_, '_, '_> {
pub struct Kept {
struct Plan {
undone! {
use antt_values::value::OPEN;
use antt_values::{Cx, Map, Name, Node, Set, Tag, Tm, Val, View};
use std::rc::Rc;
use super::facts::From;
use super::proof::{Of, P, Pf, V};
use super::read::quoted;
use super::terms::{Head, N};
use super::trail::kept;
use super::trail::{Flag, Once, Table, undone};
use super::{Search, Try};
}
}
}
}
}
}
}
