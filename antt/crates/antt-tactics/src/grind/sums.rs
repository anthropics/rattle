

















                    (Node::Add(a.0, b.0), a.1.plus(&Int::ONE, &b.1))
                    (Node::At(n.0), Lin { c, terms })
                    (Node::Mul(a.0, b.0), Lin::of(Int::ZERO).plus(&k.1.c, &x.1))
                    .iter()
                    .map(|&x| side(tc, kit, [&[0], &[1], &[2]][x as usize], under + 2)),
                    let (c, terms) = (Int::ZERO, vec![(n, Int::ONE)]);
                    let (k, x) = if a.1.terms.is_empty() { (a, b) } else { (b, a) };
                    self.toil(x.1.long_work(&k.1.c));
                (_, []) => {
                (_, [a, b, ..]) => {
                (_, [a, b, ..]) if self.operation(n) == Some(K::Add) => {
                (_, [a]) => (Node::Suc(a.0), Lin::of(Int::ONE).plus(&Int::ONE, &a.1)),
                (Some(k), _) => (Node::Num(k.clone()), Lin::of(k.clone())),
                _ => false,
                continue;
                continue;
                it.atoms
                kit.call(tc, K::BothWays, &[x, y, up, down])
                let [up, down] = [[low, high], [high, low]].map(|it| order(tc, kit, it));
                let [x, y] = [low, high].map(|it| side(tc, kit, it, under + 2));
                Some(K::Add) => true,
                Some(K::Mul) => written(0) || written(1),
                todo.pop();
                todo.push(first);
                }
                }
                }
            );
            .chain(given.map(|it| (false, it)));
            .filter(|&x| weight(x) != 0)
            .into_iter()
            .map(|x| (x, Int::from(weight(x))));
            [[&[0], &[1], &[2], &[0]], [&[1], &[0], &[2], &[1]]],
            [[&[0], &[1], &[2], &[1]], [&[1], &[0], &[2], &[0]]],
            [[&[1], &[0], &[2, 1], &[0]], [&[0], &[1], &[2], &[]]],
            [] => exs.mk(Node::Num(Int::ZERO)),
            [] => tc.m.nat_node(0),
            [x, y, ..] => exs.mk(Node::Add(vars[x], vars[y])),
            [x, y, ..] => kit.call(tc, K::Add, &[all[x], all[y]]),
            [x] => all[x],
            [x] => vars[x],
            _ => match self.operation(n) {
            _ if !seen.insert(e) => {}
            a: a.collect(),
            c: c.into(),
            eq,
            Head::Num(_) | Head::Suc => true,
            if let Some(&first) = parts.iter().find(unread) {
            if self.of_numbers.sums.contains_key(&n) {
            K::MaxCases,
            K::MinCases,
            K::SubCases,
            let (node, lin) = match (self.numeral(n), &parts[..]) {
            let atoms = Vec::from_iter(
            let had = mine.next_if(|it| it.0 == *x);
            let it = (self.ex(node), Rc::new(lin));
            let it = an_order(tc, kit, &facts, goal);
            let long = (lin.terms.iter()).map(|it| 1 + u64::from(it.1.bits() / 64));
            let p = self.pf(Pf::Same(x.0, y.0), Of::Untold);
            let parts = self.summands(n).unwrap_or_default();
            let parts = Vec::from_iter(parts.iter().map(|it| self.of_numbers.sums[it].clone()));
            let proofs = Vec::from_iter(it.facts.iter().map(|&k| tc.m.out().var([1, 0, 2][k])));
            let sum = had.map_or(k * j, |it| &it.1 + &(k * j));
            let unread = |it: &&N| !self.of_numbers.sums.contains_key(it);
            Node::Add(a, b) | Node::Mul(a, b) => todo.extend([a, b]),
            Node::At(x) => found.push(N(x)),
            Node::Num(_) => {}
            Node::Suc(a) => todo.push(a),
            None => order(tc, kit, [low, high]),
            self.as_path(p, a, b)
            self.of_numbers.sums.insert(n, it);
            self.toil(1 + long.sum::<u64>() + u64::from(lin.c.bits() / 64));
            Some(_) => {
            Some(it) if it == k => tc.m.out().var(0),
            tc.app(it.term, &[atoms, proofs].concat())
            terms.extend((!sum.is_zero()).then_some((*x, sum)));
            terms.extend(std::iter::from_fn(|| mine.next_if(|it| it.0 < *x)).cloned());
            }
            }
            }
            },
            };
        (x.1 == y.1).then(|| {
        ),
        ),
        ),
        _ => (
        _ => [[&[0], &[2]], [&[1], &[2]]],
        a,
        b: wanted.a,
        Constraint {
        eq: false,
        exs,
        exs: &exs,
        facts,
        facts: &facts,
        for (x, j) in &other.terms {
        goal,
        goal,
        K::Min => (
        K::Min => [[&[2], &[0]], [&[2], &[1]]],
        K::Sub => (
        K::Sub => [[&[2], &[0]], [&[0], &[2, 1]]],
        let [a, b] = [1, 0].map(|x| tc.m.out().var(x + under));
        let [a, b] = both.map(|it| match *it {
        let [p, q, r, s] = cases[k];
        let [x, y] = [a, b].map(|n| self.summed(n));
        let a = (0..3)
        let all = (self.terms.iter().map(|it| &it.1)).chain([&self.c]);
        let all = [a, b, kit.call(tc, op, &[a, b])];
        let body = match case {
        let c = &self.c + &(k * &other.c);
        let facts = [(false, [p, q]), (true, [r, s])]
        let facts = Vec::from_iter(facts);
        let mut mine = self.terms.iter().peekable();
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let mut todo = vec![top];
        let order = |tc: &mut Tc, kit: &mut Kit, goal| {
        let seen = match self.head(n) {
        let terms = Vec::new();
        let weight = |x| i128::from(b.contains(&x)) - i128::from(a.contains(&x));
        let words = all.map(|it| u64::from(it.bits() / 64)).sum::<u64>();
        let written = |k| self.numeral(self.kid(n, k)).is_some();
        Lin { c, terms }
        Lin { c, terms }
        match *it {
        match *s.of_numbers.exs.node(e) {
        None => tc.app(kit.le.1, &[x, y]),
        rows,
        rows,
        Says { eq, a, b }
        seen.then(|| self.kids(n))
        self.of_numbers.exs.mk(node)
        self.of_numbers.sums[&top].clone()
        self.summed(n).1
        Some(_) => kit.path(tc, x, y),
        tc.m.out().lams(2, body)
        terms.extend(mine.cloned());
        unreachable!("it holds")
        vars,
        vars: &vars,
        while let Some(&n) = todo.last() {
        words * u64::from(k.bits() / 128) + words / 4
        }
        }
        }
        }
        }
        })
        });
        };
        };
        };
    // (a side as a term under so many variables beside a and b)
    /// `self + k·other`
    /// The items of work, beside one for each atom, that long numbers take when it is multiplied by `k` and added.
    /// The number as the writer of refutations has it, and as a sum.
    /// The parts of a numeral, a successor, a sum or a multiple by a numeral, which the arithmetic sees through. None for an atom.
    /// Their equation, if they are one sum.
    facts.push(Says {
    found
    let ((by, cases), case) = (cases(op), which.checked_sub(2));
    let (Answer::Refuted(it), _) = decide(&rows, 3, 1_000) else {
    let (given, claims, rows) = (all.len(), Vec::new(), &|k| vec![(k, Int::ONE)]);
    let (mut todo, mut seen, mut found) = (all.to_vec(), Set::default(), Vec::new());
    let (rows, goal) = (&|k| vec![(k, Int::ONE)], Some((wanted, given.len())));
    let (vars, goal, blocks) = (&[][..], None, vec![Block { claims, clash }]);
    let [a, b, x, y] = [&[0], &[1], low, high].map(|it| side(tc, kit, it, under));
    let [low, high] = case.map_or_else(|| bounds(op)[which], |k| [cases[k][2], cases[k][3]]);
    let a = exs.mk(Node::Suc(wanted.b));
    let asked = Asked {
    let asked = Asked {
    let body = kit.call(tc, by, &[a, b, says, both[0], both[1]]);
    let body = tc.m.out().lams(2 + under, body);
    let both = [0, 1].map(|k| {
    let clash = Vec::from_iter(all.iter().map(|it| Int::from(it.3)).enumerate());
    let doms = Vec::from_iter([kit.nat.1; 2].into_iter().chain(given));
    let facts = &Vec::from_iter(all.iter().map(|&(eq, a, b, _)| Says { eq, a, b }));
    let given = case.map(|k| [cases[k][0], cases[k][1]]);
    let given = given.map(|it| it.map(|it| side(tc, kit, it, 0)));
    let given = given.map(|it| tc.app(kit.le.1, &it));
    let mut exs = Exs::default();
    let mut facts = Vec::from_iter(given.iter().map(|it| says(it.0, it.1)));
    let mut rows = Vec::from_iter(given.iter().map(|it| row(it.0, it.1, 0)));
    let mut says = |eq, both: [Side; 2]| {
    let row = |eq, [a, b]: [Side; 2], c: i128| {
    let says = match case {
    let side = |tc: &mut Tc, kit: &mut Kit, it: Side, under: u32| {
    let ty = tc.m.out().pis(&doms, says);
    let under = u32::from(case.is_some());
    let vars = [0, 1, 2].map(|x| exs.mk(Node::At(x)));
    let wanted = says(false, goal);
    match op {
    match op {
    pub c: Int,
    pub fn ex(&mut self, node: Node) -> Ex {
    pub fn lin(&mut self, n: N) -> Rc<Lin> {
    pub fn long_work(&self, k: &Int) -> u64 {
    pub fn of(c: Int) -> Lin {
    pub fn plus(&self, k: &Int, other: &Lin) -> Lin {
    pub fn same_sum(&mut self, a: N, b: N) -> Option<P> {
    pub fn summands(&self, n: N) -> Option<&[N]> {
    pub fn summed(&mut self, top: N) -> (Ex, Rc<Lin>) {
    pub terms: Vec<(N, Int)>,
    refutation(tc, kit, &asked, &it)
    refutation(tc, kit, &asked, &Refutation { given, blocks })
    rows.push(row(false, [goal[1], goal[0]], -1));
    s.toil(seen.len() as u64);
    tc.mk(antt_values::Node::The(ty, body))
    while let Some(e) = todo.pop() {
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
    });
    });
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Numbers as sums over atoms, and the laws of `-`, `min` and `max` as closed terms. What a term adds up to does not depend on the case.
/// `c + Σ k·x`, sorted by atom, with no `k` that is 0.
/// A law of the operation, as a closed function of `a` and `b` with its type ascribed. `which` below 2: that one of its [`bounds`];
/// A proof of the order `goal` from these equations and orders over three atoms.
/// A proof of ⊥ from facts (whether an equation, the sides, a factor) whose sum with these factors is absurd.
/// from 2 on: that the order of case `which - 2` gives the equation of the case.
/// The terms that are the atoms of these numbers.
/// The theorem on the cases of the operation, and for each case the sides of its order and of its equation.
/// Two orders that hold of `t`, which is `a - b`, `min a b` or `max a b`. Each side is a sum of some of `[a, b, t]`, by position.
fn an_order(tc: &mut Tc, kit: &mut Kit, given: &[(bool, [Side; 2])], goal: [Side; 2]) -> Written {
impl Lin {
impl Search<'_, '_, '_> {
pub fn a_law(tc: &mut Tc, kit: &mut Kit, op: K, which: usize) -> Tm {
pub fn added_up(tc: &mut Tc, kit: &mut Kit, exs: &Exs, all: &[(bool, Ex, Ex, i128)]) -> Written {
pub fn atoms_of(s: &mut Search, all: &[Ex]) -> Vec<N> {
pub fn bounds(op: K) -> [[Side; 2]; 2] {
pub fn cases(op: K) -> (K, [[Side; 4]; 2]) {
pub struct Lin {
type Side = &'static [usize];
use antt_values::{Set, Tm};
use crate::int::Int;
use crate::linear::{Answer, Block, Constraint, Refutation, decide};
use crate::omega::kit::{K, Kit};
use crate::omega::write::{Asked, Ex, Exs, Node, Says, Written, refutation};
use crate::tc::Tc;
use std::rc::Rc;
use super::proof::{Of, P, Pf};
use super::Search;
use super::terms::{Head, N};
}
}
}
}
}
}
}
}
}
