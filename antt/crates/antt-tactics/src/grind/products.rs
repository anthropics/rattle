



























                                + self.products.replaced.all().len();
                            .any(|&it| !divided && self.same(it, x))
                            .expect("a factor"),
                            .map(|j| u64::from(j.bits() / 64) * u64::from(k.bits() / 64));
                            .position(|&it| self.same(it, *x))
                            < self.products.written.all().len()
                            add(both.into(), k * j);
                            both.sort_unstable();
                            let mut both = [&m[..], &l[..]].concat();
                            self.products.written.all().len() + self.products.replaced.all().len();
                        && self.is_seen(q)
                        && self.same(self.kid(q, 0), x)
                        .for_each(|(m, k)| add(m.clone(), k.clone()));
                        added |= before
                        continue;
                        continue;
                        for (l, j) in b.iter() {
                        left.iter()
                        let before =
                        let long = (b.values())
                        return false;
                        return Ok(Some(Ok(())));
                        s.toil(long.sum::<u64>() + (b.len() * (4 + m.len())) as u64);
                        self.as_divided(t);
                        self.join(p);
                        self.met.wants.more |= !(self.ground || self.call.for_search);
                        self.multiply_out(n);
                        self.products.large.push(n);
                        || (self.multiplied_out(t).keys().flat_map(|m| m.iter()))
                        || self.extent(t)[1] > WRITTEN_OUT[0]
                        || self.products.rewritten.contains(&t)
                        || self.products.written.contains(&t)
                        || self.products.written_out.all().len() as u64 >= WRITTEN_OUT[1]
                        || self.products.written_out.contains(&key)
                        }
                    (of.iter().flat_map(|it| it.iter()))
                    )
                    a[1].saturating_add(b[1]).saturating_add(1),
                    add([].into(), Int::from(2 - of.len() as i128));
                    added = true;
                    break;
                    continue;
                    false => u64::saturating_add,
                    for (m, k) in a.iter() {
                    if !says
                    if divided {
                    if monomials <= AT_ONCE[0] && parts <= AT_ONCE[1] {
                    joined(a[0], b[0]),
                    left.remove(
                    let (a, b) = (self.kid(n, 0), self.kid(n, 1));
                    let [monomials, parts] = self.extent(n);
                    let by = self.explain(x, t);
                    let divided = quotients.contains(&t);
                    let key = (if divided { t } else { m }, t);
                    let q = self.operate(K::Div, &[a, b]);
                    let says = divided || self.numeral(t).is_some() || !self.operands(t).is_empty();
                    let to = self.put_for_a_factor(m, (&factors, k), by);
                    let whole = self.operate(K::Mul, &[b, q]);
                    None => add([n].into(), Int::ONE),
                    None => todo.push(further),
                    None => {}
                    None if asks && k < monomials => return Ok(Some(Err(Split::Equal(a, b)))),
                    s.toil(of.iter().map(|it| it.len() as u64).sum());
                    self.met.written_late |= self.used.splits > 0;
                    self.operation(q) == Some(K::Div)
                    self.products.rewritten.insert(to);
                    self.products.written_out.insert(key);
                    self.see(whole);
                    self.toil(1);
                    Some(it) => _ = known(&mut self.of_products).insert(n, it),
                    Some(k) => add([].into(), k.clone()),
                    Some(p) => {
                    true => u64::saturating_mul,
                    {
                    }
                    }
                    }
                    }
                    }
                    } else if !on {
                    } else {
                (_, &[a, b]) => Node::Add(a, b),
                (_, &[a]) => Node::Suc(a),
                (_, []) => match s.numeral(n) {
                (Some(K::Mul), &[a, b]) => Node::Mul(a, b),
                (Some(K::Mul), [a, b]) => {
                *sum = &*sum + &k;
                .entry(self.roots(&factors))
                .filter(|&it| factors.len() > 2 && self.numeral(it).is_some());
                .form(x)
                .or_insert((m, factors.clone())))
                // (`grind_qf` writes out powers alone)
                [
                ]
                _ => s.numeral(n).cloned().map_or(Node::At(n.0), Node::Num),
                _ => {
                _ => {}
                added = true;
                continue;
                continue;
                continue;
                false => Some(self.product(m)),
                for t in quotients.iter().copied().chain(self.class(x)) {
                if self.ground && !self.class(x).iter().any(a_power) {
                if self.reads_no_more() {
                it = Some(it.map_or(m, |k| self.operate(K::Mul, &[k, m])));
                let a_power = |it: &N| self.operation(*it) == Some(K::Pow);
                let divides = |&q: &N| {
                let joined = match op == Some(K::Mul) {
                let m = self.product(m);
                let mut left = factors.to_vec();
                let path = self.alike_multiplied_out(m, turned);
                let place = |x: &N| {
                let quotients = Vec::from_iter(self.users(x).into_iter().filter(divides));
                let sum = all.entry(m).or_insert(Int::ZERO);
                let turned = self.product(&turned);
                let turned = Vec::from_iter(its.iter().map(place));
                match known(&mut self.of_products).get(&further).cloned() {
                match self.follows_eq(a, b)? {
                return true;
                self.add(turned);
                self.join(path);
                self.multiply_out(n);
                Some(K::Div | K::Mod) if self.numeral(self.kid(n, 1)).is_none() => {
                Some(K::Mul) if self.kids(n).iter().all(|&it| self.numeral(it).is_none()) => {
                Some(K::Pow) => added |= self.take_in_a_power(n),
                todo.extend(parts);
                todo.pop();
                true => None,
                }
                }
                }
                }
                }
                }
                }
                }
                }
                },
                };
                };
                };
            (_, [a]) => a.map(|it| it.saturating_add(1)),
            (Head::Suc, _) | (_, Some(K::Add | K::Mul)) => self.kids(n),
            (it != Some(n)).then_some(())?;
            (op, [a, b]) => {
            .clone();
            .cloned()
            .collect()
            // (what stands too far down counts as what it is read as)
            _ => &[],
            _ => [1, 1],
            all.retain(|_, k| !k.is_zero());
            for (k, &x) in factors.iter().enumerate() {
            if !m.is_empty() {
            if !self.same(m, other) {
            if further != n {
            if known(&mut self.of_products).contains_key(&n) {
            if let Some((a, b)) = differ.filter(|_| self.value(m) != self.value(other)) {
            if made.len() < parts.len() {
            if self.ground && self.extent(n).iter().all(|&it| it <= left / 32) {
            known(&mut self.of_products).insert(n, it);
            let (other, its) = (first
            let (other, its) = (first.entry(values).or_insert((m, factors.clone()))).clone();
            let (values, factors): (Vec<_>, Vec<_>) = valued.into_iter().unzip();
            let differ = its.into_iter().zip(factors).find(|it| it.0 != it.1);
            let factors = all.keys().next().expect("a monomial").clone();
            let further = self.read_on(n);
            let had = known(&mut self.of_products);
            let it = it.expect("a summand");
            let it = make(self, n, &made);
            let it = match m.is_empty() {
            let its = it.map_or(Int::ONE, |it| self.valued(it));
            let left = self.until.saturating_sub(self.steps());
            let made = Vec::from_iter(parts.iter().filter_map(|it| had.get(it).cloned()));
            let mut add = |m: Factors, k: Int| {
            let mut all = BTreeMap::new();
            let mut it = (!k.is_one() || m.is_empty()).then(|| self.numeral_term(k));
            let mut valued = Vec::from_iter(factors.iter().map(|&x| (self.value(x), self.root(x))));
            let node = match (s.operation(n), of) {
            let numeral = self
            let opened = self.products.opened_to.get(&x).copied();
            let parts = self.operands(n).to_vec();
            match (s.operation(n), of) {
            match self.operation(n) {
            Rc::new(all)
            return Ok(Some(Ok(())));
            return self.refl(a);
            return;
            return;
            return;
            s.of_numbers.exs.mk(node)
            self.products.looked.0 += 1;
            self.products.monomials.push((n, factors.clone()));
            self.products.opened.0 += 1;
            self.products.replaced.insert(m);
            self.products.rewritten.insert(sum);
            self.put_for_a_factor(m, (factors, k), by);
            self.toil(1);
            self.toil(factors.len() as u64);
            self.without_powers(m, &factors) || put
            self.without_powers(n, &factors);
            Some((k, opened.or_else(|| Some(self.explain(x, numeral?)))?))
            sum = Some(sum.map_or(it, |sum| self.operate(K::Add, &[sum, it])));
            sum = sum + self.times(k, &its);
            valued.sort_unstable();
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
            };
            };
            };
        &mut self,
        (factors[1..].iter()).fold(factors[0], |all, &x| self.operate(K::Mul, &[all, x]))
        (self.extent(n)[0] <= AT_ONCE[0] && self.extent(n)[1] <= AT_ONCE[1]).then_some(())?;
        // (a factor that was not read may be read otherwise where the monomial stands)
        /// a monomial, and the term that was put for one of its factors
        /// an exponent and the sum that it may be, and how many of these were made cases
        /// each with its factors, two or more
        /// for a power, the path to the product that is put for it; and the monomials in which that was done
        /// how far the terms in sight have been gone through
        /// how much the case knew when it was last tried
        /// products that are no monomials
        /// products too large to be multiplied out at once, and how many of them have been taken up
        /// the order of factors is followed (factors.rs)
        /// the orders that were carried to products, each with the rest
        /// the products that it has brought
        /// two powers whose exponents were compared, with the depth
        /// what came of that, which is put for no factor in its turn
        added
        added
        added
        all
        all.filter(|it| !self.products.replaced.contains(&it.0))
        all.sort_unstable();
        false
        for (k, (m, factors)) in self.all_products().into_iter().enumerate() {
        for (m, factors) in self.all_products() {
        for (m, factors) in self.monomials().into_iter().filter(|it| it.1.len() <= 3) {
        for (m, k) in all.iter() {
        for (m, k) in all.iter().rev() {
        if a == b {
        if all.keys().flat_map(|m| m.iter()).any(unread) {
        if self.equal_factors() {
        if self.products.rewritten.contains(&n) {
        if self.reads_no_more() {
        if sum == n {
        known(&mut self.of_products)[&top].clone()
        known.map(put).is_some()
        known: fn(&mut Kept) -> &mut Map<N, T>,
        large: Stack<N>,
        let (a, b) = (self.kid(q, 0), self.kid(q, 1));
        let (a, b) = self.ends_of(path);
        let (means, mut added) = (self.how.means, false);
        let (mut first, monomials) = (Map::default(), self.monomials().len());
        let (mut first, mut added) = (Map::default(), false);
        let (whole, args) = (self.operate(K::Add, &parts), [self.term(a), self.term(b)]);
        let (x, t) = self.ends_of(by);
        let [from, to] = [x, t].map(|it| self.operate(K::Mul, &[it, rest]));
        let [x, y] = [a, b].map(|it| self.over_atoms(it));
        let all = self.monomials().into_iter();
        let all = self.multiplied_out(n);
        let all = self.multiplied_out(n);
        let all = self.products.monomials.iter();
        let first = self.alike_multiplied_out(m, from);
        let it = self.pf(Pf::Same(x, y), Of::Path(a, b));
        let known = factors.iter().enumerate().find_map(|(k, &x)| {
        let make = |s: &mut Self, n, of: &[[u64; 2]]| match (s.operation(n), of) {
        let make = |s: &mut Self, n, of: &[Rc<BTreeMap<Factors, Int>>]| {
        let make = |s: &mut Self, n: N, of: &[Ex]| {
        let mut added = false;
        let mut all = Vec::from_iter(of.iter().map(|&x| self.root(x)));
        let mut sum = Int::ZERO;
        let mut sum = None;
        let mut todo = vec![top];
        let on = means.exponents || means.more && !self.ground;
        let parts = [self.operate(K::Mul, &[b, q]), self.operate(K::Mod, &[a, b])];
        let path = self.alike_multiplied_out(n, sum);
        let path = self.by(K::DivAny, &args, Of::Path(whole, a));
        let path = self.trans(&[first, then]);
        let put = all.fold(false, |put, (m, factors)| {
        let put = |(k, by)| {
        let rest = self.product(&[&factors[..k], &factors[k + 1..]].concat());
        let sum = sum.unwrap_or_else(|| self.numeral_term(&Int::ZERO));
        let then = self.along(from, &[(0, by)], to);
        let unread = |&x: &N| matches!(self.head(x), Head::Unread(_));
        let written = (self.products.written.all().iter()).map(|&n| (n, self.kids(n).into()));
        looked: Number,
        make: impl Fn(&mut Self, N, &[T]) -> T,
        match (self.head(n), self.operation(n)) {
        Ok(None)
        Ok(put || self.a_large_product() || self.late_powers()?)
        opened: Number,
        pub apart: Stack<(N, N)>,
        pub apart_asked: Number,
        pub brought: Once<N>,
        pub carried: Once<[N; 3]>,
        pub failed_at: Number,
        pub held_apart: Once<(N, N, u64)>,
        pub monomials: Stack<(N, Factors)>,
        pub of_powers: Once<(N, N)>,
        pub opened_to: Table<N, P>,
        pub ordered: Flag,
        pub powers: Stack<N>,
        pub tried: Once<(N, N, N, u64)>,
        pub written: Once<N>,
        replaced: Once<N>,
        rewritten: Once<N>,
        self.as_path(it, a, b)
        self.folded(n, |it| &mut it.exs, make)
        self.folded(n, |it| &mut it.extents, make)
        self.folded(n, |it| &mut it.sums, make)
        self.join(path);
        self.monomials().into_iter().chain(written).collect()
        self.products.written.insert(n);
        self.see(a);
        self.see(b);
        self.see_and_join(path);
        self.see_and_join(path);
        self.see_and_join(path);
        Some(sum)
        to
        top: N,
        while let Some(&n) = self.equal.seen.get(self.products.looked.at()) {
        while let Some(&n) = self.products.large.get(self.products.opened.at()) {
        while let Some(&n) = todo.last() {
        written_out: Once<(N, N)>,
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
        });
        });
        };
        };
        };
        };
    ) -> T {
    /// `grind_qf` multiplies out whatever its steps pay for.
    /// A late means. Whether anything was added.
    /// asked for as a split.
    /// For products that differ at the values while their factors do not: two factors are proved equal (`Ok`), or with `asks` that is
    /// Its monomials before like ones are collected, and its parts as a tree.
    /// Joins `b * (a / b) + a % b` with `a`, for the quotient `q`.
    /// Joins products whose factors are the same, in any order.
    /// Joins the ends of the path, which come into sight; not if the terms that were made for it may have been left unread.
    /// Puts for a factor of a monomial a small sum, product or numeral that equals it.
    /// Puts into the monomial the product of an opened power, or a numeral, for one of its factors. Whether there was one.
    /// Rewrites the monomial `m` along `by`, which begins at factor `k`. Gives the new product.
    /// Takes in the products, powers and divisions that have come into sight. Whether anything was added.
    /// The equation of two numbers that multiply out alike.
    /// The monomials that have not been replaced.
    /// The monomials, then the other products by their two factors.
    /// The number multiplied out: a coefficient for each monomial, the empty one too.
    /// The number over the terms that are no sums, products, successors or numerals.
    /// The parts of a sum, a product or a successor.
    /// The product of these, in this order; there is one at least.
    /// the steps that the order of factors has taken
    /// The value of a product from those of its monomials, if it is small and no monomial itself.
    /// What `make` gives at the term, from what it gave at the operands.
    exs: Map<N, Ex>,
    extents: Map<N, [u64; 2]>,
    fn a_large_product(&mut self) -> bool {
    fn all_products(&self) -> Vec<(N, Factors)> {
    fn as_divided(&mut self, q: N) {
    fn equal_factors(&mut self) -> bool {
    fn extent(&mut self, n: N) -> [u64; 2] {
    fn folded<T: Clone>(
    fn multiply_out(&mut self, n: N) {
    fn operands(&self, n: N) -> &[N] {
    fn over_atoms(&mut self, n: N) -> Ex {
    fn put_for_a_factor(&mut self, m: N, (factors, k): (&[N], usize), by: P) -> N {
    pub fn alike_multiplied_out(&mut self, a: N, b: N) -> P {
    pub fn by_its_monomials(&mut self, n: N) -> Option<Int> {
    pub fn factors_to_equate(&mut self, asks: bool) -> Try<Option<Result<(), Split>>> {
    pub fn late_products(&mut self) -> Try<bool> {
    pub fn monomials(&self) -> Vec<(N, Factors)> {
    pub fn multiplied_out(&mut self, n: N) -> Rc<BTreeMap<Factors, Int>> {
    pub fn product(&mut self, factors: &[N]) -> N {
    pub fn roots(&self, of: &[N]) -> Vec<N> {
    pub fn see_and_join(&mut self, path: P) {
    pub fn take_in_products(&mut self) -> bool {
    pub fn without_powers(&mut self, m: N, factors: &[N]) -> bool {
    pub fn write_out_factors(&mut self) -> bool {
    pub spent: u64,
    pub struct Products {
    pub tried_at_a_split: bool,
    sums: Map<N, Rc<BTreeMap<Factors, Int>>>,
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Products. To the arithmetic a product of unknowns is one more unknown; here it is multiplied out, to a sum of *monomials*
//! whose factors are sorted by their numbers as terms.
/// A product is multiplied out when it is met if it has at most so many monomials, before like ones are collected, and parts as a tree.
/// A term that is put for a factor has at most so many parts, and that is done at most so often on the way to a case.
/// What lasts for the search.
const AT_ONCE: [u64; 2] = [64, 4_096];
const WRITTEN_OUT: [u64; 2] = [16, 64];
impl Search<'_, '_, '_> {
pub struct Kept {
pub type Factors = Rc<[N]>;
undone! {
use antt_values::Map;
use crate::int::Int;
use crate::omega::kit::K;
use crate::omega::write::{Ex, Node};
use std::collections::BTreeMap;
use std::rc::Rc;
use super::proof::{Of, P, Pf};
use super::splits::Split;
use super::terms::{Head, N};
use super::trail::{Flag, Number, Once, Stack, Table, undone};
use super::{Search, Try};
}
}
}
