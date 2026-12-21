// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Products. To the arithmetic a product of unknowns is one more unknown; here it is multiplied out, to a sum of *monomials*
//! whose factors are sorted by their numbers as terms.

use super::proof::{Of, P, Pf};
use super::splits::Split;
use super::terms::{Head, N};
use super::trail::{Flag, Number, Once, Stack, Table, undone};
use super::{Search, Try};
use crate::int::Int;
use crate::omega::kit::K;
use crate::omega::write::{Ex, Node};
use antt_values::Map;
use std::collections::BTreeMap;
use std::rc::Rc;

/// A product is multiplied out when it is met if it has at most so many monomials, before like ones are collected, and parts as a tree.
const AT_ONCE: [u64; 2] = [64, 4_096];
/// A term that is put for a factor has at most so many parts, and that is done at most so often on the way to a case.
const WRITTEN_OUT: [u64; 2] = [16, 64];

pub type Factors = Rc<[N]>;

undone! {
    pub struct Products {
        /// how far the terms in sight have been gone through
        looked: Number,
        /// each with its factors, two or more
        pub monomials: Stack<(N, Factors)>,
        /// products that are no monomials
        pub written: Once<N>,
        /// products too large to be multiplied out at once, and how many of them have been taken up
        large: Stack<N>,
        opened: Number,
        /// a monomial, and the term that was put for one of its factors
        written_out: Once<(N, N)>,
        /// what came of that, which is put for no factor in its turn
        rewritten: Once<N>,
        pub powers: Stack<N>,
        pub of_powers: Once<(N, N)>,
        /// two powers whose exponents were compared, with the depth
        pub held_apart: Once<(N, N, u64)>,
        /// an exponent and the sum that it may be, and how many of these were made cases
        pub apart: Stack<(N, N)>,
        pub apart_asked: Number,
        /// for a power, the path to the product that is put for it; and the monomials in which that was done
        pub opened_to: Table<N, P>,
        replaced: Once<N>,
        /// the order of factors is followed (factors.rs)
        pub ordered: Flag,
        /// the products that it has brought
        pub brought: Once<N>,
        pub tried: Once<(N, N, N, u64)>,
        /// the orders that were carried to products, each with the rest
        pub carried: Once<[N; 3]>,
        /// how much the case knew when it was last tried
        pub failed_at: Number,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    extents: Map<N, [u64; 2]>,
    sums: Map<N, Rc<BTreeMap<Factors, Int>>>,
    exs: Map<N, Ex>,
    /// the steps that the order of factors has taken
    pub spent: u64,
    pub tried_at_a_split: bool,
}

impl Search<'_, '_, '_> {
    /// The parts of a sum, a product or a successor.
    fn operands(&self, n: N) -> &[N] {
        match (self.head(n), self.operation(n)) {
            (Head::Suc, _) | (_, Some(K::Add | K::Mul)) => self.kids(n),
            _ => &[],
        }
    }

    /// What `make` gives at the term, from what it gave at the operands.
    fn folded<T: Clone>(
        &mut self,
        top: N,
        known: fn(&mut Kept) -> &mut Map<N, T>,
        make: impl Fn(&mut Self, N, &[T]) -> T,
    ) -> T {
        let mut todo = vec![top];
        while let Some(&n) = todo.last() {
            if known(&mut self.of_products).contains_key(&n) {
                todo.pop();
                continue;
            }
            // (what stands too far down counts as what it is read as)
            let further = self.read_on(n);
            if further != n {
                match known(&mut self.of_products).get(&further).cloned() {
                    Some(it) => _ = known(&mut self.of_products).insert(n, it),
                    None => todo.push(further),
                }
                continue;
            }
            let parts = self.operands(n).to_vec();
            let had = known(&mut self.of_products);
            let made = Vec::from_iter(parts.iter().filter_map(|it| had.get(it).cloned()));
            if made.len() < parts.len() {
                todo.extend(parts);
                continue;
            }
            self.toil(1);
            let it = make(self, n, &made);
            known(&mut self.of_products).insert(n, it);
        }
        known(&mut self.of_products)[&top].clone()
    }

    /// Its monomials before like ones are collected, and its parts as a tree.
    fn extent(&mut self, n: N) -> [u64; 2] {
        let make = |s: &mut Self, n, of: &[[u64; 2]]| match (s.operation(n), of) {
            (op, [a, b]) => {
                let joined = match op == Some(K::Mul) {
                    true => u64::saturating_mul,
                    false => u64::saturating_add,
                };
                [
                    joined(a[0], b[0]),
                    a[1].saturating_add(b[1]).saturating_add(1),
                ]
            }
            (_, [a]) => a.map(|it| it.saturating_add(1)),
            _ => [1, 1],
        };
        self.folded(n, |it| &mut it.extents, make)
    }

    /// The number multiplied out: a coefficient for each monomial, the empty one too.
    pub fn multiplied_out(&mut self, n: N) -> Rc<BTreeMap<Factors, Int>> {
        let make = |s: &mut Self, n, of: &[Rc<BTreeMap<Factors, Int>>]| {
            let mut all = BTreeMap::new();
            let mut add = |m: Factors, k: Int| {
                let sum = all.entry(m).or_insert(Int::ZERO);
                *sum = &*sum + &k;
            };
            match (s.operation(n), of) {
                (Some(K::Mul), [a, b]) => {
                    for (m, k) in a.iter() {
                        let long = (b.values())
                            .map(|j| u64::from(j.bits() / 64) * u64::from(k.bits() / 64));
                        s.toil(long.sum::<u64>() + (b.len() * (4 + m.len())) as u64);
                        for (l, j) in b.iter() {
                            let mut both = [&m[..], &l[..]].concat();
                            both.sort_unstable();
                            add(both.into(), k * j);
                        }
                    }
                }
                (_, []) => match s.numeral(n) {
                    Some(k) => add([].into(), k.clone()),
                    None => add([n].into(), Int::ONE),
                },
                _ => {
                    s.toil(of.iter().map(|it| it.len() as u64).sum());
                    (of.iter().flat_map(|it| it.iter()))
                        .for_each(|(m, k)| add(m.clone(), k.clone()));
                    add([].into(), Int::from(2 - of.len() as i128));
                }
            }
            all.retain(|_, k| !k.is_zero());
            Rc::new(all)
        };
        self.folded(n, |it| &mut it.sums, make)
    }

    /// The number over the terms that are no sums, products, successors or numerals.
    fn over_atoms(&mut self, n: N) -> Ex {
        let make = |s: &mut Self, n: N, of: &[Ex]| {
            let node = match (s.operation(n), of) {
                (Some(K::Mul), &[a, b]) => Node::Mul(a, b),
                (_, &[a, b]) => Node::Add(a, b),
                (_, &[a]) => Node::Suc(a),
                _ => s.numeral(n).cloned().map_or(Node::At(n.0), Node::Num),
            };
            s.of_numbers.exs.mk(node)
        };
        self.folded(n, |it| &mut it.exs, make)
    }

    /// The equation of two numbers that multiply out alike.
    pub fn alike_multiplied_out(&mut self, a: N, b: N) -> P {
        if a == b {
            return self.refl(a);
        }
        let [x, y] = [a, b].map(|it| self.over_atoms(it));
        let it = self.pf(Pf::Same(x, y), Of::Path(a, b));
        self.as_path(it, a, b)
    }

    /// The product of these, in this order; there is one at least.
    pub fn product(&mut self, factors: &[N]) -> N {
        (factors[1..].iter()).fold(factors[0], |all, &x| self.operate(K::Mul, &[all, x]))
    }

    /// Joins the ends of the path, which come into sight; not if the terms that were made for it may have been left unread.
    pub fn see_and_join(&mut self, path: P) {
        if self.reads_no_more() {
            return;
        }
        let (a, b) = self.ends_of(path);
        self.see(a);
        self.see(b);
        self.join(path);
    }

    fn multiply_out(&mut self, n: N) {
        let all = self.multiplied_out(n);
        // (a factor that was not read may be read otherwise where the monomial stands)
        let unread = |&x: &N| matches!(self.head(x), Head::Unread(_));
        if all.keys().flat_map(|m| m.iter()).any(unread) {
            return;
        }
        let mut sum = None;
        for (m, k) in all.iter().rev() {
            let mut it = (!k.is_one() || m.is_empty()).then(|| self.numeral_term(k));
            if !m.is_empty() {
                let m = self.product(m);
                it = Some(it.map_or(m, |k| self.operate(K::Mul, &[k, m])));
            }
            let it = it.expect("a summand");
            sum = Some(sum.map_or(it, |sum| self.operate(K::Add, &[sum, it])));
        }
        let sum = sum.unwrap_or_else(|| self.numeral_term(&Int::ZERO));
        if sum == n {
            let factors = all.keys().next().expect("a monomial").clone();
            self.products.monomials.push((n, factors.clone()));
            self.without_powers(n, &factors);
            return;
        }
        self.products.written.insert(n);
        if self.products.rewritten.contains(&n) {
            self.products.rewritten.insert(sum);
        }
