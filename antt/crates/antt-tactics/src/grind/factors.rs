



























                            0 => &it.at[1],
                            1 => &all.iter().find(of)?.at[2],
                            _ => return None,
                        (k.bits() <= BITS).then(|| sum + k * whole)
                        continue;
                        false => [-NEAR, NEAR],
                        let of = |c: &&Choice| self.same(c.x, m[0]) && self.same_rest(c, it);
                        let whole = match m.len() {
                        return Ok(Some(Ok(())));
                        return Ok(true);
                        true => [(lower.x == zero).into(); 2],
                        | self.carried(second.0, second.1, &[b.x])
                        };
                    && !(self.same(a.x, b.x) || self.same(c, d))
                    && let Some(by) = self.follows_eq(b.x, sum)?
                    && let Some(equal) = self.follows_eq(y, z)?
                    && let Some(first) = self.below_or_at([a.x, b.x], &[c, d])?
                    && let Some(second) = self.below_or_at([c, d], &[a.x, b.x])?
                    && self.carried(both, by, &a.rest)
                    && self.carried(first.0, first.1, &[c])
                    && self.multiplied_out(x).keys().next() != Some(&[x].into())
                    &a.at[k] + &b.at[k]
                    .filter(|it| rest.len() == 1 && it.1.is_one() && !it.0.is_empty());
                    .first_key_value()
                    [a, b].map(|it| self.product(&it.rest)),
                    all.push(self.choice(x, rest, n));
                    asked[which] = asked[which].or(Some(Err(Split::Order(both[0], both[1]))));
                    continue;
                    continue;
                    continue;
                    continue;
                    if self.carries(both, &a.rest)? {
                    if self.carries(both, &q.rest)? {
                    let [from, to] = [y, z].map(|it| self.operate(K::Mul, &[it, b.x]));
                    let both = self.with_a_gap([a.x, b.x], d);
                    let both = self.with_a_gap([lower.x, upper.x], d);
                    let gaps = match any {
                    let path = self.along(from, &[(0, by)], to);
                    let path = self.along(from, &[(0, equal)], to);
                    let Some(d) = Self::broken(lower, upper, gaps).next() else {
                    let sum = self.multiplied_out(side);
                    let which = usize::from(b.x == zero);
                    near.extend((0..=ABOVE).map(|d| x + &Int::from(d)));
                    near.extend(met.iter().map(|c| c - &Int::ONE));
                    near.push(Int::ONE);
                    near.reverse();
                    None => Err(Stop::Open(None)),
                    return Ok(true);
                    return Ok(true);
                    return Ok(true);
                    return Ok(true);
                    return Ok(true);
                    self.products.brought.insert(m);
                    self.see_and_join(path);
                    self.see_and_join(path);
                    self.with_a_gap([a.x, b.x], d),
                    Some(Err(it)) => s.split(it, goal),
                    Some(Ok(())) => s.close(goal),
                    sum.iter().try_fold(Int::ZERO, |sum, (m, k)| {
                    }
                    }
                    })
                    };
                    };
                );
                ..q.clone()
                .filter(|&k| factors.len() <= 3 && (k == 0 || factors[k - 1] != factors[k]))
                .filter_map(|&n| self.numeral(n).filter(|k| k.bits() <= BITS).cloned()),
                .iter()
                .seen
                all.push(self.choice(factors[k], rest.into(), m));
                at: [Int::ZERO, q.at[1].clone(), Int::ZERO],
                continue;
                continue;
                false => match s.order_quotients()? {
                for (lower, upper) in [(q, b), (b, q)] {
                for d in Vec::from_iter(Self::broken(a, b, gaps)).into_iter().rev() {
                if !self.is_seen(m) {
                if !self.is_seen(to)
                if !self.products.brought.contains(&n)
                if !self.same_rest(a, b) || more == self.times(&gap, &a.at[1]) {
                if &a.at[2] + &more > b.at[2]
                if (product < whole) != upper || product == whole {
                if broken && self.carries([a, b], &it.rest)? {
                if let Some(by) = self.asks(both, &[y, z])?
                if self.best_bound(it, upper, &near)? {
                if self.same(a.x, b.x) || !self.same_rest(a, b) {
                if upper {
                if upper {
                let (both, [y, z]) = (
                let (c, d) = (a.rest[0], b.rest[0]);
                let (gap, more) = (&b.at[0] - &a.at[0], &b.at[2] - &a.at[2]);
                let (x, at) = (self.operate(K::Add, &[a.x, b.x]), |k: usize| {
                let (x, y) = (self.kid(n, k), self.kid(n, 1 - k));
                let [from, to] = [b.x, sum].map(|it| self.operate(K::Mul, &[it, rest]));
                let [x, rest, whole] = &it.at;
                let above = self.suc(a.x);
                let at = [at(0), a.at[1].clone(), at(2)];
                let broken = worth(a).zip(worth(b)).is_some_and(|(a, b)| a > b);
                let its = self.value(x);
                let less = self.operate(K::Sub, &[b.x, above]);
                let m = self.product(m);
                let monomial = rest
                let more = gain(&a.at[0], &b.at[0], &a.at[1]) + gain(&a.at[1], &b.at[1], &b.at[0]);
                let mut near = met.clone();
                let mut worth = |side| {
                let product = &self.times(x, rest);
                let rest = [&factors[..k], &factors[k + 1..]].concat();
                let rest = monomial.map_or([y].into(), |it| it.0.clone());
                let rest = self.multiplied_out(y);
                let rest = self.product(&a.rest);
                let Some(d) = Self::broken(a, b, [0, 1]).next() else {
                let sum = self.operate(K::Add, &[above, less]);
                near.dedup();
                near.retain(|c| if upper { c >= x } else { c <= x && c.is_pos() });
                near.sort_unstable();
                None => to = k,
                others.insert(0, Choice { x, at, ..q.clone() });
                return Ok(Some((both, by)));
                self.by_the_order_of_factors(goal).ok_or(stop)
                self.products.brought.insert(side);
                self.times(&all, &its)
                self.toil(1);
                self.toil(all.len() as u64);
                self.toil(near.iter().map(|c| 1 + u64::from(c.bits() / 256)).sum());
                Some(by) => (best, from) = (Some((both, by, k)), k + 1),
                true => s.close(goal),
                x: zero,
                {
                {
                {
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
                } else {
                });
                },
                };
                };
            && !self.products.monomials.is_empty()
            && !std::mem::replace(&mut self.of_products.tried_at_a_split, true);
            &a.at[0] + &d <= b.at[0] && &a.at[2] + &(&d * &a.at[1]) > b.at[2]
            (whole < it.at[2]) == upper && whole != it.at[2]
            0 => [a, b],
            1.. => [self.operate(K::Add, &[a, by]), b],
            [y, a, b].map(|it| self.term(it)),
            _ => [a, self.operate(K::Add, &[b, by])],
            _ => done,
            at,
            brought: self.products.brought.contains(&whole),
            done => done,
            Err(stop) if first && !stop.is_final() => {
            Err(stop) if outermost && !stop.is_final() => self.by_large_records(goal).ok_or(stop),
            false => (factors.iter()).fold(Int::ONE, |all, &x| {
            false => Ok(None),
            for b in (all.iter()).filter(|b| a.at[0] < b.at[0] && !(a.brought && b.brought)) {
            for b in of_the_text().filter(|b| a.at[1] == b.at[1] && a.rest.len() != b.rest.len()) {
            for b in others.iter().chain([&none]) {
            for b in pairs().filter(|b| a.at[0] <= b.at[0] && a.at[1] <= b.at[1]) {
            for b in upper.iter().filter(|b| !(a.brought && b.brought)) {
            for it in all {
            for it in all.iter().filter(|it| !it.brought) {
            for k in (0..factors.len())
            for k in [0, 1] {
            for m in self.multiplied_out(side).keys().filter(|m| m.len() > 1) {
            if !(any || quotient || self.users(q.x).iter().any(by_it)) {
            if !self.is_seen(side) {
            if let [a, b] = Vec::from_iter(others.iter().filter(|it| !it.brought))[..] {
            if let Some(by) = self.asks(both, y)? {
            let both = if upper { [it.x, c] } else { [c, it.x] };
            let both = self.with_a_gap(both, d);
            let by_it = |it: &N| divides(it) && self.same(self.kid(*it, 1), q.x);
            let c = self.numeral_term(&all[k]);
            let d = Int::from(d);
            let divides = |it: &N| self.operation(*it) == Some(K::Div);
            let k = if best.is_none() { 0 } else { (from + to) / 2 };
            let mut others = Vec::from_iter(all.iter().filter(other).cloned());
            let none = Choice {
            let other = |b: &&Choice| quotient && !self.same(q.x, b.x) && self.same_rest(q, b);
            let quotient = !any && self.class(q.x).iter().any(divides);
            let Says::Le(a, b) = self.says(fact.says) else {
            let whole = self.times(&all[best.2], &it.at[1]);
            match s.order_factors()? {
            match self.asks(both, &it.rest)? {
            rest,
            return false;
            return None;
            return None;
            return Ok(false);
            return Ok(found);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(Some(Ok(())));
            return Ok(Some(Ok(())));
            s.products.ordered.0 = true;
            self.equal
            self.order(sides[0], sides[1]),
            true => self.follows_le(a, b),
            true => self.value(whole),
            x,
            {
            || self.both_factors(&all)?
            || self.bounds(&all)?
            || self.bounds(&written)?
            || self.by_equal_rests(&all)?
            || self.monotonicity(&all, &all, [-1, -1])?)
            || self.monotonicity(&all, &written, [0, 1])?
            || self.orders_at_hand(&all)?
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
            }),
            };
            };
        &mut self,
        (least..=most).filter(|&d| {
        );
        );
        // (for the sums and comparisons that are made with other choices)
        // (one inside a short share leaves steps for those to come)
        a.rest.len() == b.rest.len() && self.roots(&a.rest) == self.roots(&b.rest)
        all: &[Choice],
        any: bool,
        Choice {
        done.ok()
        first_of_the_text(all)
        first_of_the_text(all)
        for (m, factors) in self.monomials() {
        for a in all {
        for a in lower {
        for a in of_the_text() {
        for a in pairs() {
        for d in [1, 0] {
        for fact in self.facts.all.so_far() {
        for n in self.products.written.all().to_vec() {
        for q in all.iter().filter(|it| !it.brought) {
        for side in sides {
        for upper in [true, false] {
        if !self.products.carried.insert([a, b, y]) {
        if !self.products.ordered.0 {
        if !self.products.ordered.0 {
        if let found @ Some(_) = self.against_near_numbers(&all, false)? {
        if self.ground || self.products.ordered.0 || self.products.monomials.is_empty() {
        if self.monotonicity(&written, &both, [0, 1])?
        if std::mem::replace(&mut self.products.failed_at.0, known) == known {
        let ([y, a, b], says) = (
        let (mut best, mut from, mut to) = (None, 0, all.len());
        let (zero, mut asked) = (self.numeral_term(&Int::ZERO), [None; 2]);
        let all = self.of_monomials();
        let all = self.of_monomials();
        let at = [self.value(x), self.worth(&rest), self.value(whole)];
        let began = self.steps();
        let best = best.filter(|best| {
        let both = [&written[..], &all[..]].concat();
        let by = self.asks(both, y)?;
        let by = self.by(K::LeMul, &[y, a, b, by], Of::Type(self.ty(says)));
        let by = self.numeral_term(&Int::from(d.abs()));
        let done = match self.split(it, goal) {
        let done = self.a_try(left.min(near).min(room / SHARE[1]), |s| {
        let first = self.tries == 0
        let gain = |a: &Int, b: &Int, by: &Int| if a < b { by.clone() } else { Int::ZERO };
        let key = (self.root(a), self.root(b), self.product(y), since);
        let known = known as u64 + self.epoch();
        let known = self.equal.seen.len() + self.equal.joined.len() + self.facts.all.len();
        let left = SHARE[0].saturating_sub(self.of_products.spent);
        let met = Vec::from_iter(
        let mut all = Vec::new();
        let mut all = Vec::new();
        let near = (self.tc.room() / SHARE[1]).max(left / 2);
        let of_the_text = || all.iter().filter(|it| !it.brought);
        let outermost = self.tries == 0 && self.way.path.is_empty();
        let pairs = || all.iter().filter(|it| !it.brought && it.rest.len() == 1);
        let room = self.ceiling.saturating_sub(began);
        let sides = [a, b].map(|it| self.operate(K::Mul, &[y, it]));
        let since = (self.products.carried.all().len() as u64) << 32 | self.way.depth.0;
        let whole = self.product(factors);
        let written = self.as_written();
        let y = self.product(y);
        match d {
        match done {
        match self.is_seen(whole) {
        match self.products.tried.insert(key) {
        Ok(asked[0].or(asked[1]))
        Ok(best.is_some_and(|(both, by, _)| self.carried(both, by, &it.rest)))
        Ok(by.is_some_and(|by| self.carried(both, by, y)))
        Ok(false)
        Ok(false)
        Ok(false)
        Ok(false)
        Ok(false)
        Ok(false)
        Ok(None)
        Ok(self.monotonicity(&all, &all, [0, 1])?
        self.against_near_numbers(&all, true)
        self.know_an_order(sides[0], sides[1], by);
        self.of_products.spent += self.steps() - began;
        self.toil(at.iter().map(|it| u64::from(it.bits() / 16)).sum::<u64>() / 16 * 16);
        self.toil(self.equal.seen.len() as u64);
        true
        while from < to {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if self.by_the_difference(&all)? {
        } else if self.call.for_search {
        } else if self.met.wants.more && !self.how.means.more {
        })
        });
        });
        };
    ) -> Try<Option<Result<(), Split>>> {
    /// `a < b` if that follows, else `a ≤ b`.
    /// A late means: a new fact (`Ok`), or the split that it takes.
    /// A proof of `a ≤ b`. It is sought once in a case, until this means has added something.
    /// Before a split, if the order of factors is followed: adds one new fact. Whether there was one.
    /// Carries an order at hand, each of whose unknowns is a factor with one rest.
    /// Carries an order of factors, with one of these gaps, to two products with one rest.
    /// Carries the best bound that follows for the factor, out of `all`, which go from the weakest to the best.
    /// Compares a quotient with another factor, the sum of two or a small number, and a divisor with a small number; with `any`, each
    /// factor with 0.
    /// Makes the split. If its cases fail, large records are tried after the outermost split, and the order of factors after the first
    /// Orders `a * c` and `b * d`, by way of `b * c`.
    /// outside tries with a product in sight.
    /// Products as they are written, by a factor that is no atom.
    /// Searches the case again with the order of factors, if that brings something.
    /// Takes in `y * a ≤ y * b`, from `by : a ≤ b`. Whether that is new.
    /// The gaps `d` from `least` to `most` at which `a.x + d ≤ b.x` holds at the values and what it means for the products does not.
    /// The same where the two rests are written otherwise, and their equation follows.
    /// The sides of `a + d ≤ b`; a negative `d` goes to the other side.
    /// The value of the product if it is in sight, else the product of its factors' values.
    /// the values of the factor, of the rest and of the whole
    /// this means has brought it
    /// Two products with one rest differ by their factors' difference times the rest, which is a product in its turn.
    all
    all.retain(|it| it.at.iter().all(|k| k.bits() <= BITS));
    all.retain(|it| it.brought || left.checked_sub(1).map(|less| left = less).is_some());
    at: [Int; 3],
    brought: bool,
    fn against_near_numbers(
    fn as_written(&mut self) -> Vec<Choice> {
    fn asks(&mut self, [a, b]: [N; 2], y: &[N]) -> Try<Option<P>> {
    fn below_or_at(&mut self, both: [N; 2], y: &[N]) -> Try<Option<([N; 2], P)>> {
    fn best_bound(&mut self, it: &Choice, upper: bool, all: &[Int]) -> Try<bool> {
    fn both_factors(&mut self, all: &[Choice]) -> Try<bool> {
    fn bounds(&mut self, all: &[Choice]) -> Try<bool> {
    fn broken(a: &Choice, b: &Choice, [least, most]: [i128; 2]) -> impl Iterator<Item = i128> {
    fn by_equal_rests(&mut self, all: &[Choice]) -> Try<bool> {
    fn by_the_difference(&mut self, all: &[Choice]) -> Try<bool> {
    fn carried(&mut self, [a, b]: [N; 2], by: P, y: &[N]) -> bool {
    fn carries(&mut self, both: [N; 2], y: &[N]) -> Try<bool> {
    fn choice(&mut self, x: N, rest: Factors, whole: N) -> Choice {
    fn monotonicity(&mut self, lower: &[Choice], upper: &[Choice], gaps: [i128; 2]) -> Try<bool> {
    fn of_monomials(&mut self) -> Vec<Choice> {
    fn orders_at_hand(&mut self, all: &[Choice]) -> Try<bool> {
    fn same_rest(&self, a: &Choice, b: &Choice) -> bool {
    fn with_a_gap(&mut self, [a, b]: [N; 2], d: i128) -> [N; 2] {
    fn worth(&mut self, factors: &[N]) -> Int {
    let mut left = CHOICES;
    pub fn by_the_order_of_factors(&mut self, goal: Goal) -> Option<P> {
    pub fn order_factors(&mut self) -> Try<bool> {
    pub fn order_quotients(&mut self) -> Try<Option<Result<(), Split>>> {
    pub fn split_or_order(&mut self, it: Split, goal: Goal) -> Try<P> {
    rest: Factors,
    x: N,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Products follow the order of their factors: `y * a ≤ y * b` is added from `a ≤ b`, where the values break it.
/// A product as one of its factors times the rest.
/// An upper bound is sought so far above the value.
/// How many choices of a factor are looked at, among monomials and among products as they are written.
/// Of those with short values, keeps the first `CHOICES` that this means has not brought, and all that it has.
/// The greatest gap at which a quotient is compared with another factor.
/// The steps that a search has for this; a try takes at most one part in so many of those left to the call.
/// Values and bounds of more bits are passed over.
const ABOVE: i128 = 15;
const BITS: u32 = 4_096;
const CHOICES: usize = 16;
const NEAR: i128 = 2;
const SHARE: [u64; 2] = [100_000, 25];
fn first_of_the_text(mut all: Vec<Choice>) -> Vec<Choice> {
impl Search<'_, '_, '_> {
struct Choice {
use crate::int::Int;
use crate::omega::kit::K;
use super::products::Factors;
use super::proof::{Of, P};
use super::says::Says;
use super::search::Goal;
use super::splits::Split;
use super::terms::N;
use super::{Search, Stop, Try};
}
}
}
