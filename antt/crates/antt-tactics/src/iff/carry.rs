// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The evidence of a round of ↔ steps, and the functions that are written from it.

use crate::simp::rounds::Fired;
use crate::tc::Tc;
use antt_values::{Binder, Cx, Labels, Machine, Name, Node, Tm, Val};

/// A type that has changed. Its terms lie in `cx`, whose variables have the types from before the round.
pub struct Step {
    pub cx: Cx,
    pub stood: Val,
    pub left: Tm,
    pub by: By,
    /// it is made of pairs alone, each of which has been held to its type
    pub typed: bool,
}

/// A step, by its place among the steps of the round; `None`: nothing has changed.
pub type Part = Option<usize>;

pub enum By {
    /// An instance: a `pair` of functions whose first leads to what is left (from it, if `turned`), or the proof of a fact.
    /// `beneath`: the steps that a congruence takes in.
    Lemma {
        proof: Tm,
        pair: bool,
        turned: bool,
        fired: Box<Fired>,
        beneath: Vec<usize>,
    },
    /// domain and codomain
    Arrow(Name, Part, Part),
    /// for each field its step; and whether each is bound over the later ones, at the type that stood
    Fields(Labels, Vec<Part>, bool),
    Tail(Tail),
}

/// The fields from `from` on, of `of`, taken as one pair. `into`: how many fields take their place.
#[derive(Clone, Copy)]
pub struct Tail {
    pub from: usize,
    pub of: usize,
    pub into: usize,
    pub step: usize,
}

/// The places that step `k` rewrites, in the order in which their steps were made; a step that stands twice counts once.
pub fn fired(steps: Vec<Step>, k: usize) -> Vec<Fired> {
    let (mut all, mut met) = (Vec::new(), vec![false; steps.len()]);
    met[k] = true;
    // (a step comes after those beneath it)
    for (k, step) in steps.into_iter().enumerate().rev() {
        let beneath = match step.by {
            _ if !met[k] => continue,
            By::Lemma { fired, beneath, .. } => {
                all.push(*fired);
                beneath
            }
            By::Arrow(_, dom, cod) => Vec::from_iter(dom.into_iter().chain(cod)),
            By::Fields(_, parts, _) => Vec::from_iter(parts.into_iter().flatten()),
            By::Tail(tail) => vec![tail.step],
        };
        beneath.into_iter().for_each(|it| met[it] = true);
    }
    all.reverse();
    all
}

/// The function to what step `k` leaves, if `forward`, else from it, as a term of the step's context.
pub fn function(tc: &mut Tc, steps: &[Step], k: usize, forward: bool) -> Tm {
    if let By::Lemma {
        proof,
        pair: true,
        turned,
        ..
    } = steps[k].by
    {
        return half(tc, proof, forward == turned);
    }
    let (x, fixed) = (tc.m.out().var(0), steps[k].cx.depth);
    let mut carry = Carry {
        steps,
        fixed,
        bound: Vec::new(),
    };
    let body = carry.over(tc, Some(k), forward, (x, fixed + 1));
    let x = tc.m.name("x");
    tc.m.out().lam(x, Binder::Term, body)
}

/// A proof of `stood ↔ left`, or, `turned`, of `left ↔ stood`.
pub fn pair(tc: &mut Tc, steps: &[Step], k: usize, turned: bool) -> Tm {
    match steps[k].by {
        By::Lemma {
            proof,
            pair: true,
            turned: its,
            ..
        } if its == turned => proof,
        _ => {
            let both = [!turned, turned].map(|forward| function(tc, steps, k, forward));
            tuple(tc, &both)
        }
    }
}

fn half(tc: &mut Tc, pair: Tm, second: bool) -> Tm {
    let label = tc.m.out().position(second.into());
    tc.mk(Node::Proj(pair, label))
}

pub fn tuple(tc: &mut Tc, fields: &[Tm]) -> Tm {
    let labels = tc.m.out().positions(fields.len());
    tc.mk(Node::Rec(labels, fields))
}

fn fields(tc: &mut Tc, of: Tm, which: std::ops::Range<usize>) -> Vec<Tm> {
    let one = |k| {
        let label = tc.m.out().position(k);
        tc.mk(Node::Proj(of, label))
    };
    which.map(one).collect()
