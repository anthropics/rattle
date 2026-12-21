// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One round of ↔ steps: from the outside in, through function types, products and congruences.

use super::carry::{self, By, Part, Step, Tail};
use super::congruence;
use crate::no::{self, Res};
use crate::rules::{Gives, Round, Rules};
use crate::simp::apply::{Instance, Place};
use crate::simp::once;
use crate::simp::rounds::{Fired, Refused};
use crate::tc::Tc;
use crate::walk::Way;
use antt_values::{Cx, Labels, Map, Name, Node, Scope, Set, Sort, Tm, Val, View};

/// What a round of ↔ steps gives.
pub struct Mapped {
    /// A checked function with its type ascribed: from what is left to what stood, or, `forward`, the other way.
    pub map: Tm,
    pub left: Val,
    pub fired: Vec<Fired>,
    /// what `Fired::around` points into
    pub ways: Vec<(Way, usize)>,
}

/// One round over the type `ty`. `None`: nothing was rewritten.
pub fn round(
    tc: &mut Tc,
    rules: &mut Rules,
    (cx, ty): (Cx, Val),
    forward: bool,
) -> Res<Option<Result<Mapped, Refused>>> {
    let mut walk = Walk {
        rules,
        steps: Vec::new(),
        quiet: Set::default(),
        seen: Map::default(),
        ways: Vec::new(),
        inside: usize::MAX,
        first: true,
    };
    let whole = walk.place(tc, cx, ty, Way::ROOT)?;
    let Some(k) = whole.filter(|_| !walk.rules.gave_up) else {
        return Ok(None);
    };
    let (map, step) = (carry::function(tc, &walk.steps, k, forward), &walk.steps[k]);
    let (left, typed) = (step.left, step.typed);
    let (fired, ways) = (carry::fired(walk.steps, k), walk.ways);
    let stood = tc.m.quote(cx, ty);
    let [from, to] = match forward {
        true => [stood, left],
        false => [left, stood],
    };
    let to = tc.m.shift(to, 1);
    let arrow = tc.m.out().pi(Name(0), from, to);
    if !typed {
        // (what stood is typed already)
        let refused = match tc.sort(cx, left) {
            Ok(_) => {
                let arrow = tc.m.eval_in(cx.env, arrow);
                let refused = tc.check(cx, map, arrow).is_err();
                refused.then_some(no::Part::Kernel(cx, map, arrow))
            }
            Err(_) => Some(no::Part::Kernel(cx, arrow, Val::NONE)),
        };
        if let Some(kernel) = refused {
            return Ok(Some(Err(Refused {
                by: once(fired.iter().map(|it| it.equation)),
                a_function: true,
                kernel,
            })));
        }
    }
    let (map, left) = (tc.mk(Node::The(arrow, map)), tc.m.eval_in(cx.env, left));
    Ok(Some(Ok(Mapped {
        map,
        left,
        fired,
        ways,
    })))
}

/// The function of a round applied to a term, written as a `let`, so that the kernel forms no function type and checks the term against
/// a stated type. `infers`: the result has to tell its type.
pub fn applied(tc: &mut Tc, map: Tm, term: Tm, infers: bool) -> Tm {
    let Node::The(arrow, f) = tc.m.node(map) else {
        unreachable!("the function of a round")
    };
    let Node::Pi(from, to) = tc.m.node(arrow) else {
        unreachable!("its type")
    };
    let mut body = match tc.m.node(f) {
        Node::Lam(_, body) => body,
        _ => {
            let (f, x) = (tc.m.shift(f, 1), tc.m.out().var(0));
            tc.app(f, &[x])
        }
    };
    if infers {
        body = tc.mk(Node::The(to, body));
    }
    let x = tc.m.name("x");
    tc.m.out().let_in(x, from, term, body)
}

pub struct Walk<'r> {
    pub rules: &'r mut Rules,
    pub steps: Vec<Step>,
    /// types in which nothing is rewritten, wherever they stand
    quiet: Set<Val>,
    /// what became of a type in a context
    seen: Map<(Val, Val), Part>,
    /// the way to each place that was entered, with the number of the place around it; and the number of the one in hand
    ways: Vec<(Way, usize)>,
    inside: usize,
    /// nothing has been rewritten yet
    first: bool,
}

impl Walk<'_> {
    /// What becomes of the type `ty` of `cx`.
    pub fn place(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
        tc.m.deeper();
        if tc.steps() > self.rules.breaks_off_at() {
            self.rules.gives_up();
        }
        let folded = tc.fold(ty);
        if self.rules.gave_up || self.quiet.contains(&folded) {
            return Ok(None);
        }
        if let Some(&known) = self.seen.get(&(folded, cx.env.list)) {
            // (so that what lies around it does not count as quiet)
            self.rules.kept.asked += 1;
            return Ok(known);
        }
        let asked = (self.rules.kept.asked, tc.look_ups());
        let around = std::mem::replace(&mut self.inside, self.ways.len());
        self.ways.push((way, around));
        let came = self.anew(tc, cx, ty, way)?;
        self.inside = around;
        if came.is_none() && asked == (self.rules.kept.asked, tc.look_ups()) {
            self.quiet.insert(folded);
        } else {
            self.seen.insert((folded, cx.env.list), came);
        }
        Ok(came)
    }

    fn anew(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
        let at = at(cx, ty);
        let may_fit = self.may_fit(tc, ty);
        if let Some(step) = self.by_a_lemma(tc, &may_fit, &at, way)? {
            return Ok(Some(step));
        }
        let head = tc.m.force(ty);
        match tc.m.view(head) {
            View::Pi(..) => self.arrow(tc, cx, ty, way),
            View::RecTy(labels, fields) => {
                let all = (tc.m.scope_of(head), fields);
                let flat = fields.len() > 2 && labels == tc.m.out().positions(fields.len());
                if flat && let Some(step) = self.tail(tc, (cx, ty), all, way)? {
                    return Ok(Some(step));
                }
                self.fields(tc, (cx, ty), labels, all, way)
            }
            _ => congruence::through(self, tc, &may_fit, &at, way),
        }
    }

    fn may_fit(&mut self, tc: &mut Tc, ty: Val) -> Vec<usize> {
        let heads = tc.heads(None, ty);
        (self.rules.has.equations).may_fit(tc, Round::Iff, (&heads, false), None)
    }

    /// By the first of these equations that applies and is no congruence.
    fn by_a_lemma(&mut self, tc: &mut Tc, all: &[usize], at: &Place, way: Way) -> Res<Part> {
        let equations = self.rules.has.equations.clone();
        for &n in all {
            if congruence::of(tc, &equations[n]).is_some() {
                continue;
            }
            let Some(by) = self.rules.tried_at(tc, n, at, self.first)? else {
                continue;
            };
            let left = match equations[n].gives {
                Gives::Proof => unit(tc, at),
                _ => Some(tc.m.quote(at.cx, by.to)),
            };
            if let Some(left) = left {
                return Ok(Some(self.made(n, at, way, (by, left), Vec::new())));
            }
        }
        Ok(None)
    }

    /// The step by an instance. `beneath`: the steps that a congruence takes in.
    pub fn made(
        &mut self,
        equation: usize,
        at: &Place,
        way: Way,
