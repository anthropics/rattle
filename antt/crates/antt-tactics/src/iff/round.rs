



















                    let written = tc.m.quote(inner, cod);
                    named(tc, written)
                    return Ok(Some(step));
                && (!tc.m.terms.rooted(tc.m.text_in(pi)) || {
                (inner, x) = tc.m.assume_so(inner, its, true);
                [last] => last,
                _ => Some(tc.m.quote(at.cx, by.to)),
                a_function: true,
                break;
                by: once(fired.iter().map(|it| it.equation)),
                continue;
                continue;
                Gives::Proof => unit(tc, at),
                if flat && let Some(step) = self.tail(tc, (cx, ty), all, way)? {
                kernel,
                let (left, by) = in_place_of_a_tail(tc, &before, fields.len(), rest);
                let all = (tc.m.scope_of(head), fields);
                let arrow = tc.m.eval_in(cx.env, arrow);
                let flat = fields.len() > 2 && labels == tc.m.out().positions(fields.len());
                let refused = tc.check(cx, map, arrow).is_err();
                let rest = (tail, self.steps[tail].left);
                part.is_some_and(|it| tc.m.terms.mentions(self.steps[it].left, x, x + 1))
                parts[k] = self.place(tc, places[k].0, places[k].1, way.further(k as u32))?;
                ref rest => record(tc, rest),
                refused.then_some(no::Part::Kernel(cx, map, arrow))
                return Ok(Some(self.made(n, at, way, (by, left), Vec::new())));
                return Ok(Some(self.step((cx, ty), left, by)));
                self.fields(tc, (cx, ty), labels, all, way)
                }
                });
            (inner, x) = tc.m.assume_so(inner, its, true);
            // (so that what lies around it does not count as quiet)
            _ => congruence::through(self, tc, &may_fit, &at, way),
            all.extend(fields)
            around: if own == way { around } else { self.inside },
            at: *at,
            before.push((inner, its));
            beneath,
            by,
            by,
            cx,
            end: Tm::default(),
            equation,
            Err(_) => Some(no::Part::Kernel(cx, arrow, Val::NONE)),
            false => self.place(tc, cx, dom, way.further(0))?,
            fired: fired.into(),
            if !(binds && parts[k + 1..].iter().zip(0..).any(names)) {
            if all.is_empty() {
            if binds {
            if congruence::of(tc, &equations[n]).is_some() {
            if from > 0 && of - from > 2 && labels == tc.m.out().positions(fields.len()) =>
            if let Some(left) = left {
            if let Some(tail) = self.by_a_lemma(tc, all, &at(inner, pair), way)? {
            left,
            let (f, x) = (tc.m.shift(f, 1), tc.m.out().var(0));
            let (its, mut x) = (tc.m.later_in(scope, field), Val::DEAD);
            let all = may_fit.get_or_insert_with(|| self.may_fit(tc, pair));
            let it = self.left(tc, (part, at, stood));
            let its = tc.m.later_in(scope, fields[k]);
            let left = match equations[n].gives {
            let names = |(part, x): (&Part, u32)| {
            let pair = record(tc, &[fields[k], rest]);
            let pair = tc.m.eval_in(scope, pair);
            let rest = match fields[k + 1..] {
            let Some(by) = self.rules.tried_at(tc, n, at, self.first)? else {
            let way = if k == 0 { way } else { way.further(k as u32) };
            let x;
            Ok(_) => {
            pair: it.gives != Gives::Proof,
            places.push((inner, its));
            proof,
            put: Tm::default(),
            return Ok(known);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(Some(Err(Refused {
            return Ok(Some(step));
            scope = tc.m.push_on(scope, x);
            scope = tc.m.push_on(scope, x);
            self.quiet.insert(folded);
            self.rules.gives_up();
            self.rules.kept.asked += 1;
            self.seen.insert((folded, cx.env.list), came);
            stood,
            tc.app(f, &[x])
            tc.m.shift(it, depth - at.depth)
            true => None,
            turned: it.back,
            typed,
            View::Pi(..) => self.arrow(tc, cx, ty, way),
            View::RecTy(labels, fields) => {
            way,
            || tc.mentions_its_variable(pi)
            }
            }
            }
            }
            }
            }
            }
            }
            })));
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        (by, left): (Instance, Tm),
        (cx, ty): (Cx, Val),
        (cx, ty): (Cx, Val),
        (mut scope, fields): (Scope, &[Tm]),
        (mut scope, fields): (Scope, &[Tm]),
        (self.rules.has.equations).may_fit(tc, Round::Iff, (&heads, false), None)
        // (a blank's text takes all the variables around it, though its solution may name none)
        // (what stood is typed already)
        _ => all.push(rest),
        _ => {
        at: &Place,
        beneath: Vec<usize>,
        body = tc.mk(Node::The(to, body));
        cx,
        equation: usize,
        false => [left, stood],
        fired,
        first: true,
        for &field in fields {
        for &n in all {
        for k in (0..fields.len()).rev().filter(|&k| !named[k]) {
        for k in 0..fields.len() - 1 {
        from,
        if came.is_none() && asked == (self.rules.kept.asked, tc.look_ups()) {
        if from.is_none() && to.is_none() {
        if let Some(&known) = self.seen.get(&(folded, cx.env.list)) {
        if let Some(kernel) = refused {
        if let Some(step) = self.by_a_lemma(tc, &may_fit, &at, way)? {
        if parts.iter().all(Option::is_none) {
        if self.rules.gave_up || self.quiet.contains(&folded) {
        if tc.steps() > self.rules.breaks_off_at() {
        inside: false,
        inside: usize::MAX,
        into: all.len() - from,
        labels: Labels,
        left,
        let (binds, mut places) = (named.contains(&true), Vec::with_capacity(fields.len()));
        let (inner, x) = tc.m.assume_so(cx, dom, true);
        let (it, proof) = (&self.rules.has.equations[equation], by.proof);
        let (mut inner, mut before, mut may_fit) = (cx, Vec::new(), None);
        let (named, mut inner) = (tc.m.named_later(fields), cx);
        let (own, around) = self.ways[self.inside];
        let [a, b] = [(from, cx, dom), (to, inner, cod)].map(|it| self.left(tc, it));
        let all = parts.iter().copied().zip(places).zip(cx.depth..);
        let all = Vec::from_iter(all.map(under_those_before));
        let around = std::mem::replace(&mut self.inside, self.ways.len());
        let asked = (self.rules.kept.asked, tc.look_ups());
        let at = at(cx, ty);
        let by = By::Fields(labels, parts, binds);
        let by = By::Lemma {
        let came = self.anew(tc, cx, ty, way)?;
        let cod = tc.m.pi_cod(pi, x);
        let equations = self.rules.has.equations.clone();
        let fired = Fired {
        let folded = tc.fold(ty);
        let from = match is_named {
        let head = tc.m.force(ty);
        let heads = tc.heads(None, ty);
        let is_named = to.is_some_and(|k| named(tc, self.steps[k].left))
        let left = tc.m.out().pi(name, a, b);
        let left = tc.mk(Node::RecTy(labels, &all));
        let may_fit = self.may_fit(tc, ty);
        let mut parts: Vec<Part> = vec![None; fields.len()];
        let name = tc.m.terms.binder(tc.m.text_in(pi));
        let named = |tc: &Tc, t| tc.m.terms.mentions(t, 0, 1);
        let refused = match tc.sort(cx, left) {
        let Some((dom, pi)) = tc.term_pi(ty) else {
        let to = self.place(tc, inner, cod, way.further(1))?;
        let typed = matches!(&by, By::Lemma { pair: true, beneath, .. } if typed(beneath));
        let typed = |beneath: &[usize]| beneath.iter().all(|&k| self.steps[k].typed);
        let under_those_before = |((part, (at, stood)), depth): ((_, (Cx, _)), u32)| {
        map,
        match tc.m.view(head) {
        Node::Lam(_, body) => body,
        Node::RecTy(labels, fields @ [_, _, ..])
        of,
        Ok(came)
        Ok(None)
        Ok(None)
        Ok(Some(self.step((cx, ty), left, by)))
        Ok(Some(self.step((cx, ty), left, By::Arrow(name, from, to))))
        part.map_or_else(|| tc.m.quote(cx, stood), |k| self.steps[k].left)
        part: None,
        quiet: Set::default(),
        return None;
        return Ok(None);
        rules,
        seen: Map::default(),
        self.first = false;
        self.inside = around;
        self.step((at.cx, at.v), left, by)
        self.steps.len() - 1
        self.steps.push(Step {
        self.ways.push((way, around));
        step,
        steps: Vec::new(),
        tc.m.deeper();
        tc: &mut Tc,
        tc: &mut Tc,
        true => [stood, left],
        ty: Val::NONE,
        unreachable!("its type")
        unreachable!("the function of a round")
        v,
        way: Way,
        way: Way,
        way: Way,
        ways,
        ways: Vec::new(),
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
        }
        }
        } else {
        });
        };
        };
        };
        };
        };
        };
    (cx, ty): (Cx, Val),
    (left, By::Tail(tail))
    (step, rest): (usize, Tm),
    ) -> Res<Part> {
    ) -> Res<Part> {
    ) -> usize {
    /// A checked function with its type ascribed: from what is left to what stood, or, `forward`, the other way.
    /// A product's last fields as a pair, the longest run first, under the fields before them.
    /// as hypotheses.
    /// By the first of these equations that applies and is no congruence.
    /// Each field that no later one names, as it stands or as it is left, from the last. If some field is named, all are bound, and serve
    /// nothing has been rewritten yet
    /// The step by an instance. `beneath`: the steps that a congruence takes in.
    /// the way to each place that was entered, with the number of the place around it; and the number of the one in hand
    /// types in which nothing is rewritten, wherever they stand
    /// what `Fired::around` points into
    /// what became of a type in a context
    /// What becomes of the type `ty` of `cx`.
    /// What is left of a part, or the part as it stands.
    before: &[(Cx, Val)],
    first: bool,
    fn anew(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
    fn arrow(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
    fn by_a_lemma(&mut self, tc: &mut Tc, all: &[usize], at: &Place, way: Way) -> Res<Part> {
    fn fields(
    fn left(&self, tc: &mut Tc, (part, cx, stood): (Part, Cx, Val)) -> Tm {
    fn may_fit(&mut self, tc: &mut Tc, ty: Val) -> Vec<usize> {
    fn step(&mut self, (cx, stood): (Cx, Val), left: Tm, by: By) -> usize {
    fn tail(
    forward: bool,
    if !typed {
    if infers {
    inside: usize,
    let (fired, ways) = (carry::fired(walk.steps, k), walk.ways);
    let (left, typed) = (step.left, step.typed);
    let (map, left) = (tc.mk(Node::The(arrow, map)), tc.m.eval_in(cx.env, left));
    let (map, step) = (carry::function(tc, &walk.steps, k, forward), &walk.steps[k]);
    let [from, to] = match forward {
    let arrow = tc.m.out().pi(Name(0), from, to);
    let from = before.len();
    let labels = tc.m.out().positions(fields.len());
    let left = if from == 0 { rest } else { record(tc, &all) };
    let levels = tc.m.levels(&[level]);
    let mut all = Vec::from_iter(before.iter().map(|it| tc.m.quote(it.0, it.1)));
    let mut body = match tc.m.node(f) {
    let mut walk = Walk {
    let Node::Pi(from, to) = tc.m.node(arrow) else {
    let Node::The(arrow, f) = tc.m.node(map) else {
    let Some(k) = whole.filter(|_| !walk.rules.gave_up) else {
    let Sort::Kan(level) = tc.m.sort_of(at.cx.depth, at.v) else {
    let stood = tc.m.quote(cx, ty);
    let tail = Tail {
    let to = tc.m.shift(to, 1);
    let unit = tc.m.record_id(tc.looks.prim()?.unit);
    let whole = walk.place(tc, cx, ty, Way::ROOT)?;
    let x = tc.m.name("x");
    match tc.m.node(rest) {
    of: usize,
    Ok(Some(Ok(Mapped {
    Place {
    pub fired: Vec<Fired>,
    pub fn made(
    pub fn place(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
    pub left: Val,
    pub map: Tm,
    pub rules: &'r mut Rules,
    pub steps: Vec<Step>,
    pub ways: Vec<(Way, usize)>,
    quiet: Set<Val>,
    rules: &mut Rules,
    seen: Map<(Val, Val), Part>,
    Some(tc.m.reference(Node::Record(unit, levels)))
    tc.m.out().let_in(x, from, term, body)
    tc.mk(Node::RecTy(labels, fields))
    tc: &mut Tc,
    tc: &mut Tc,
    ways: Vec<(Way, usize)>,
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
    })))
    };
    };
    };
    };
    };
    };
    };
    };
) -> (Tm, By) {
) -> Res<Option<Result<Mapped, Refused>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! One round of ↔ steps: from the outside in, through function types, products and congruences.
/// `Unit` at the level of the place.
/// a stated type. `infers`: the result has to tell its type.
/// if it is written as a product.
/// One round over the type `ty`. `None`: nothing was rewritten.
/// The function of a round applied to a term, written as a `let`, so that the kernel forms no function type and checks the term against
/// What a round of ↔ steps gives.
/// What is left of a product of `of` fields: `rest` behind the fields `before`. What three fields or more have become is spread out,
fn at(cx: Cx, v: Val) -> Place {
fn in_place_of_a_tail(
fn record(tc: &mut Tc, fields: &[Tm]) -> Tm {
fn unit(tc: &mut Tc, at: &Place) -> Option<Tm> {
impl Walk<'_> {
pub fn applied(tc: &mut Tc, map: Tm, term: Tm, infers: bool) -> Tm {
pub fn round(
pub struct Mapped {
pub struct Walk<'r> {
use antt_values::{Cx, Labels, Map, Name, Node, Scope, Set, Sort, Tm, Val, View};
use crate::no::{self, Res};
use crate::rules::{Gives, Round, Rules};
use crate::simp::apply::{Instance, Place};
use crate::simp::once;
use crate::simp::rounds::{Fired, Refused};
use crate::tc::Tc;
use crate::walk::Way;
use super::carry::{self, By, Part, Step, Tail};
use super::congruence;
}
}
}
}
}
}
}
}
}
