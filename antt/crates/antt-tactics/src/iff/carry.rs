


















                        (false, _) => {}
                        (true, false) => self.binds(tc, (carried, depth), parts[k]),
                        (true, true) => self.binds(tc, (field, depth), None),
                    all.push(carried);
                    false => self.binds(tc, (y, depth), None),
                    let carried = self.over(tc, parts[k], forward, (field, depth));
                    let field = tc.mk(Node::Proj(x, label));
                    match (bound, forward) {
                    return proof;
                    true => self.binds(tc, (given, depth), dom),
                    }
                ..
                1 => all.push(carried),
                _ => all.extend(fields(tc, carried, 0..into)),
                all.push(*fired);
                beneath
                for (k, &label) in tc.m.terms.labels(labels).iter().enumerate() {
                if !pair {
                let (f, y, depth) = (tc.m.shift(x, 1), tc.m.out().var(0), depth + 1);
                let applied = tc.app(f, &[given]);
                let body = self.over(tc, cod, forward, (applied, depth));
                let bound = (self.fixed, &self.bound[..]);
                let f = half(tc, proof, forward == turned);
                let given = self.over(tc, dom, !forward, (y, depth));
                let mut all = Vec::with_capacity(parts.len());
                let proof = moved(tc.m, bound, (proof, step.cx.depth), depth);
                let proof = proof.expect("each variable is bound");
                match forward {
                pair = vec![pair[0], tuple(tc, &pair[1..])];
                pair,
                proof,
                tc.app(f, &[x])
                tc.m.out().lam(name, Binder::Term, body)
                tc.mk(Node::Rec(labels, &all))
                turned,
                }
                }
                }
            (0, _) => x,
            (_, &[one]) => one,
            (_, spread) => tuple(tc, spread),
            ..
            _ if !met[k] => continue,
            all.extend(fields(tc, rest, 0..of - from - 1));
            By::Arrow(_, dom, cod) => Vec::from_iter(dom.into_iter().chain(cod)),
            By::Arrow(name, dom, cod) => {
            By::Fields(_, parts, _) => Vec::from_iter(parts.into_iter().flatten()),
            By::Fields(labels, ref parts, bound) => {
            By::Lemma {
            By::Lemma { fired, beneath, .. } => {
            By::Lemma { pair: false, .. } if forward => tuple(tc, &[]),
            By::Tail(tail) => self.over_a_tail(tc, tail, forward, (x, depth)),
            By::Tail(tail) => vec![tail.step],
            if pair.len() > 2 {
            let both = [!turned, turned].map(|forward| function(tc, steps, k, forward));
            let carried = self.over(tc, Some(tail.step), true, (pair, depth));
            let mut pair = fields(tc, x, from..of);
            let pair = tuple(tc, &pair);
            match into {
            pair: true,
            proof,
            return if from == 0 { carried } else { tuple(tc, &all) };
            return Some(term);
            return x;
            tuple(tc, &both)
            turned: its,
            }
            }
            }
            }
            }
            }
            } => {
        (all.iter()).for_each(|&field| self.binds(tc, (field, depth), None));
        (self.bound).push(Bound(it, untold.map(|part| (part.cx, part.stood))));
        ..
        _ => {
        all.extend(fields(tc, pair, 0..2));
        beneath.into_iter().for_each(|it| met[it] = true);
        beneath: Vec<usize>,
        bound: Vec::new(),
        By::Lemma {
        fired: Box<Fired>,
        fixed,
        if forward {
        if let Some(rest) = all.pop_if(|_| of - from > 2) {
        it
        let before = (l - fixed) as usize;
        let beneath = match step.by {
        let Bound((term, depth), untold) = *bound.get(before)?;
        let given = match (from, &fields(tc, x, from..from + into)[..]) {
        let had = self.bound.len();
        let it = match step.by {
        let label = tc.m.out().position(k);
        let mut all = fields(tc, x, 0..from);
        let pair = self.over(tc, Some(tail.step), false, (given, depth));
        let Some((cx, ty)) = untold else {
        let Some(step) = part.map(|k| &self.steps[k]) else {
        let Tail { from, of, into, .. } = tail;
        let term = m.shift(term, to - depth);
        let ty = m.quote(cx, ty);
        let ty = moved(m, (fixed, &bound[..before]), (ty, cx.depth), to)?;
        let untold = part.filter(|_| !tc.m.infers(it.0)).map(|k| &self.steps[k]);
        pair: bool,
        pair: true,
        proof,
        proof: Tm,
        return half(tc, proof, forward == turned);
        self.bound.truncate(had);
        Some(m.out().mk(Node::The(ty, term)))
        steps,
        tc.m.deeper();
        tc.mk(Node::Proj(of, label))
        tuple(tc, &all)
        turned,
        turned: bool,
        }
        }
        }
        } if its == turned => proof,
        };
        };
        };
        };
        };
    // (a step comes after those beneath it)
    /// `beneath`: the steps that a congruence takes in.
    /// `it` stands for the next variable, whose type `part` may have changed.
    /// An instance: a `pair` of functions whose first leads to what is left (from it, if `turned`), or the proof of a fact.
    /// domain and codomain
    /// for each field its step; and whether each is bound over the later ones, at the type that stood
    /// it is made of pairs alone, each of which has been held to its type
    /// What `x` is carried to.
    all
    all.reverse();
    Arrow(Name, Part, Part),
    bound: Vec<Bound>,
    Fields(Labels, Vec<Part>, bool),
    fixed: u32,
    fn binds(&mut self, tc: &Tc, it: At, part: Part) {
    fn over(&mut self, tc: &mut Tc, part: Part, forward: bool, (x, depth): At) -> Tm {
    fn over_a_tail(&mut self, tc: &mut Tc, tail: Tail, forward: bool, (x, depth): At) -> Tm {
    for (k, step) in steps.into_iter().enumerate().rev() {
    if let By::Lemma {
    Lemma {
    let (mut all, mut met) = (Vec::new(), vec![false; steps.len()]);
    let (x, fixed) = (tc.m.out().var(0), steps[k].cx.depth);
    let body = carry.over(tc, Some(k), forward, (x, fixed + 1));
    let label = tc.m.out().position(second.into());
    let labels = tc.m.out().positions(fields.len());
    let mut carry = Carry {
    let one = |k| {
    let x = tc.m.name("x");
    m.deeper();
    m.moved_by(t, [from, to, fixed], &|m, l| {
    match steps[k].by {
    met[k] = true;
    pub by: By,
    pub cx: Cx,
    pub from: usize,
    pub into: usize,
    pub left: Tm,
    pub of: usize,
    pub step: usize,
    pub stood: Val,
    pub typed: bool,
    steps: &'s [Step],
    Tail(Tail),
    tc.m.out().lam(x, Binder::Term, body)
    tc.mk(Node::Proj(pair, label))
    tc.mk(Node::Rec(labels, fields))
    which.map(one).collect()
    {
    }
    }
    }
    }
    }
    }
    } = steps[k].by
    })
    },
    };
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The evidence of a round of ↔ steps, and the functions that are written from it.
/// A proof of `stood ↔ left`, or, `turned`, of `left ↔ stood`.
/// A step, by its place among the steps of the round; `None`: nothing has changed.
/// A term of a step's context, with what stands for its variables, at depth `to`.
/// A term with the depth of its context.
/// A type that has changed. Its terms lie in `cx`, whose variables have the types from before the round.
/// The fields from `from` on, of `of`, taken as one pair. `into`: how many fields take their place.
/// The function to what step `k` leaves, if `forward`, else from it, as a term of the step's context.
/// The places that step `k` rewrites, in the order in which their steps were made; a step that stands twice counts once.
/// What stands for a variable of a step's context; and the type to state, if the term does not tell it.
/// Writes a function's body. The levels below `fixed` are those of the steps' contexts.
fn fields(tc: &mut Tc, of: Tm, which: std::ops::Range<usize>) -> Vec<Tm> {
fn half(tc: &mut Tc, pair: Tm, second: bool) -> Tm {
fn moved(m: &mut Machine, (fixed, bound): (u32, &[Bound]), (t, from): At, to: u32) -> Option<Tm> {
impl Carry<'_> {
pub enum By {
pub fn fired(steps: Vec<Step>, k: usize) -> Vec<Fired> {
pub fn function(tc: &mut Tc, steps: &[Step], k: usize, forward: bool) -> Tm {
pub fn pair(tc: &mut Tc, steps: &[Step], k: usize, turned: bool) -> Tm {
pub fn tuple(tc: &mut Tc, fields: &[Tm]) -> Tm {
pub struct Step {
pub struct Tail {
pub type Part = Option<usize>;
struct Bound(At, Option<(Cx, Val)>);
struct Carry<'s> {
type At = (Tm, u32);
use antt_values::{Binder, Cx, Labels, Machine, Name, Node, Tm, Val};
use crate::simp::rounds::Fired;
use crate::tc::Tc;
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
