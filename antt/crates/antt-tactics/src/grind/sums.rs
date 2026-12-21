// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers as sums over atoms, and the laws of `-`, `min` and `max` as closed terms. What a term adds up to does not depend on the case.

use super::Search;
use super::proof::{Of, P, Pf};
use super::terms::{Head, N};
use crate::int::Int;
use crate::linear::{Answer, Block, Constraint, Refutation, decide};
use crate::omega::kit::{K, Kit};
use crate::omega::write::{Asked, Ex, Exs, Node, Says, Written, refutation};
use crate::tc::Tc;
use antt_values::{Set, Tm};
use std::rc::Rc;

/// `c + Σ k·x`, sorted by atom, with no `k` that is 0.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Lin {
    pub c: Int,
    pub terms: Vec<(N, Int)>,
}

impl Lin {
    /// `self + k·other`
    pub fn plus(&self, k: &Int, other: &Lin) -> Lin {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let mut mine = self.terms.iter().peekable();
        for (x, j) in &other.terms {
            terms.extend(std::iter::from_fn(|| mine.next_if(|it| it.0 < *x)).cloned());
            let had = mine.next_if(|it| it.0 == *x);
            let sum = had.map_or(k * j, |it| &it.1 + &(k * j));
            terms.extend((!sum.is_zero()).then_some((*x, sum)));
        }
        terms.extend(mine.cloned());
        let c = &self.c + &(k * &other.c);
        Lin { c, terms }
    }

    /// The items of work, beside one for each atom, that long numbers take when it is multiplied by `k` and added.
    pub fn long_work(&self, k: &Int) -> u64 {
        let all = (self.terms.iter().map(|it| &it.1)).chain([&self.c]);
        let words = all.map(|it| u64::from(it.bits() / 64)).sum::<u64>();
        words * u64::from(k.bits() / 128) + words / 4
    }

    pub fn of(c: Int) -> Lin {
        let terms = Vec::new();
        Lin { c, terms }
    }
}

/// The terms that are the atoms of these numbers.
pub fn atoms_of(s: &mut Search, all: &[Ex]) -> Vec<N> {
    let (mut todo, mut seen, mut found) = (all.to_vec(), Set::default(), Vec::new());
    while let Some(e) = todo.pop() {
        match *s.of_numbers.exs.node(e) {
            _ if !seen.insert(e) => {}
            Node::Num(_) => {}
            Node::At(x) => found.push(N(x)),
            Node::Suc(a) => todo.push(a),
            Node::Add(a, b) | Node::Mul(a, b) => todo.extend([a, b]),
        }
    }
    s.toil(seen.len() as u64);
    found
}

/// Two orders that hold of `t`, which is `a - b`, `min a b` or `max a b`. Each side is a sum of some of `[a, b, t]`, by position.
pub fn bounds(op: K) -> [[Side; 2]; 2] {
    match op {
        K::Sub => [[&[2], &[0]], [&[0], &[2, 1]]],
        K::Min => [[&[2], &[0]], [&[2], &[1]]],
        _ => [[&[0], &[2]], [&[1], &[2]]],
    }
}

type Side = &'static [usize];

/// The theorem on the cases of the operation, and for each case the sides of its order and of its equation.
pub fn cases(op: K) -> (K, [[Side; 4]; 2]) {
    match op {
        K::Sub => (
            K::SubCases,
            [[&[1], &[0], &[2, 1], &[0]], [&[0], &[1], &[2], &[]]],
        ),
        K::Min => (
            K::MinCases,
            [[&[0], &[1], &[2], &[0]], [&[1], &[0], &[2], &[1]]],
        ),
        _ => (
            K::MaxCases,
            [[&[0], &[1], &[2], &[1]], [&[1], &[0], &[2], &[0]]],
        ),
    }
}

/// A law of the operation, as a closed function of `a` and `b` with its type ascribed. `which` below 2: that one of its [`bounds`];
/// from 2 on: that the order of case `which - 2` gives the equation of the case.
pub fn a_law(tc: &mut Tc, kit: &mut Kit, op: K, which: usize) -> Tm {
    let ((by, cases), case) = (cases(op), which.checked_sub(2));
    let [low, high] = case.map_or_else(|| bounds(op)[which], |k| [cases[k][2], cases[k][3]]);
    let given = case.map(|k| [cases[k][0], cases[k][1]]);
    // (a side as a term under so many variables beside a and b)
    let side = |tc: &mut Tc, kit: &mut Kit, it: Side, under: u32| {
        let [a, b] = [1, 0].map(|x| tc.m.out().var(x + under));
        let all = [a, b, kit.call(tc, op, &[a, b])];
        match *it {
            [] => tc.m.nat_node(0),
            [x] => all[x],
            [x, y, ..] => kit.call(tc, K::Add, &[all[x], all[y]]),
        }
    };
    let under = u32::from(case.is_some());
    let both = [0, 1].map(|k| {
        let [p, q, r, s] = cases[k];
        let facts = [(false, [p, q]), (true, [r, s])]
            .into_iter()
            .chain(given.map(|it| (false, it)));
        let facts = Vec::from_iter(facts);
        let order = |tc: &mut Tc, kit: &mut Kit, goal| {
            let it = an_order(tc, kit, &facts, goal);
            let atoms = Vec::from_iter(
                it.atoms
                    .iter()
                    .map(|&x| side(tc, kit, [&[0], &[1], &[2]][x as usize], under + 2)),
            );
            let proofs = Vec::from_iter(it.facts.iter().map(|&k| tc.m.out().var([1, 0, 2][k])));
            tc.app(it.term, &[atoms, proofs].concat())
        };
        let body = match case {
            None => order(tc, kit, [low, high]),
            Some(it) if it == k => tc.m.out().var(0),
            Some(_) => {
                let [x, y] = [low, high].map(|it| side(tc, kit, it, under + 2));
                let [up, down] = [[low, high], [high, low]].map(|it| order(tc, kit, it));
                kit.call(tc, K::BothWays, &[x, y, up, down])
            }
        };
        tc.m.out().lams(2, body)
    });
    let [a, b, x, y] = [&[0], &[1], low, high].map(|it| side(tc, kit, it, under));
    let says = match case {
        None => tc.app(kit.le.1, &[x, y]),
        Some(_) => kit.path(tc, x, y),
