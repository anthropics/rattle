














                    && let Some(p) = self.follows_eq(e, value)? =>
                    && let Some(then) = self.by_its_exponent(c, sum)
                    .is_some_and(|k| k <= BITS && bits * k <= BITS)
                    break;
                    continue;
                    continue;
                    let path = self.at_the_exponent(n, by, then);
                    return Ok(Some(Err(Split::Equal(x, value))));
                    return Ok(Some(Ok(())));
                    return Ok(true);
                    return Ok(true);
                    self.open_by(n, path);
                    self.products.apart.push((k, sum));
                    self.see_and_join(p);
                .all(|&it| self.numeral(it).is_none() || cheap(it)))
                .iter()
                _ => break,
                _ => {}
                continue;
                if !matches!(apart.to_i128(), Some(1..=APART)) {
                if let Some(by) = self.follows_eq(k, sum)?
                if n == m || !self.same(c, base) || self.products.held_apart.contains(&key) {
                if self.products.opened_to.get(&n).is_some() {
                let ((c, k), (base, j)) = (self.base_and_exponent(n), self.base_and_exponent(m));
                let apart = &self.value(k) - &self.value(j);
                let apart = self.numeral_term(&apart);
                let key = (n, m, self.way.depth.0);
                let sum = self.operate(K::Add, &[j, apart]);
                None if !self.same(e, value)
                None if self.head(k) == Head::Suc => self.kid(k, 0),
                return (first, k);
                self.products.held_apart.insert(key);
                self.small(it)
                self.toil(1);
                Some(k @ 1..) if k <= FACTORS as i128 => self.numeral_term(&Int::from(k - 1)),
                Some(x) if zero && self.how.means.widest || self.follows_le(x, most)?.is_some() => {
                {
                {
                }
                }
                }
                }
                }
                }
                } else if self.products.apart.iter().all(|it| it.0 != k) {
            ([a, b]
            (self.trans(&[first, then]), k)
            .then_some(())?;
            _ => self.refl(least),
            _ if down.is_empty() => return None,
            down.push(match self.small(k) {
            for &m in all {
            form.is_some_and(|it| self.opened(n, it))
            if from == to {
            if self.numeral(c).is_none() || self.operated(n) == Some(self.value(n)) {
            let (a, b) = (self.kid(e, 0), self.kid(e, 1));
            let (c, e) = self.base_and_exponent(n);
            let (most, sum) = (self.numeral_term(&Int::from(APART)), self.lin(e));
            let (whole, (power, product)) = (power(self, k), self.ends_of(less));
            let (whole, both) = (power(self, e), [power(self, a), power(self, b)]);
            let (zero, value) = (value.is_zero(), self.numeral_term(&value));
            let [from, to] = [power, product].map(|it| self.operate(K::Mul, &[c, it]));
            let bits = (self.numeral(c)).map_or(0, |it| i128::from(it.bits().div_ceil(8) * 8));
            let by = self.explain(own, e);
            let cheap = |it| {
            let first = self.by_path(K::PowStep, &[c, j], [whole, from]);
            let form = (self.form(self.kid(n, 1))).filter(|&it| self.head(it) == Head::Suc);
            let open = (sum.terms.iter().map(|it| it.0)).find(|&x| self.form(x).is_none());
            let then = self.along(from, &[(1, less)], to);
            let to = self.operate(K::Mul, &both);
            let value = self.value(open.unwrap_or(e));
            let wants = &mut self.met.wants;
            match open {
            path = self.at_the_exponent(n, by, path);
            return added;
            return false;
            return false;
            return Ok(added);
            return Ok(None);
            return Ok(Some(Err(Split::Equal(k, sum))));
            return Some(self.by_path(K::PowSum, &[c, a, b], [whole, to]));
            self.products.apart_asked.0 += 1;
            self.without_powers(m, &factors);
            Some(0) => self.by_path(K::PowNone, &[c], [least, one]),
            wants.exponents |= less.is_some() || !plain || step && self.ground;
            wants.more |= step && less.is_none() && !self.ground;
            wants.widest |= open;
            }
            }
            }
            }
            });
            };
        (self.kid(n, 0), self.kid(n, 1))
        // (the exponent and those below it, as far as successors show)
        else {
        for &n in all {
        for (m, factors) in self.monomials() {
        for n in self.products.powers.so_far() {
        if !self.call.for_search {
        if added || !self.how.means.widest {
        if let Some(&(k, sum)) = self.products.apart.get(self.products.apart_asked.at()) {
        if own != e {
        if self.operation(e) == Some(K::Add) {
        if self.products.opened_to.get(&n).is_some() || !self.products.of_powers.insert((n, e)) {
        let (at, says) = ([less, e].map(|it| self.term(it)), self.order(one, n));
        let (c, e) = self.base_and_exponent(n);
        let (c, own) = self.base_and_exponent(n);
        let (least, one) = (power(self, last), self.numeral_term(&Int::ONE));
        let (less, one) = (self.numeral_term(&less), self.numeral_term(&Int::ONE));
        let (step, means) = (self.head(e) == Head::Suc, self.how.means);
        let added = all.iter().filter(|&&n| self.by_its_own_form(n)).count() > 0;
        let added = due && self.opened(n, e);
        let all = self.products.powers.so_far();
        let at = Vec::from_iter(at.iter().map(|&it| self.term(it)));
        let by = self.by(K::PowPos, &at, Of::Type(ty));
        let by_the_class = |&n: &N| {
        let due = means.exponents || step && (means.more || self.numeral(c).is_some());
        let first = match self.small(last) {
        let first = self.along(n, &[(1, by)], to);
        let last = down.pop()?;
        let less = (self.numeral(c).filter(|it| it.is_pos())).map(|it| it - &Int::ONE);
        let mut down = vec![e];
        let open = self.numeral(e).is_none();
        let plain = open && self.operation(e) != Some(K::Add);
        let power = |s: &mut Self, k| s.operate(K::Pow, &[c, k]);
        let Some(less) = less.filter(|_| means.exponents && self.products.of_powers.insert((n, n)))
        let Some(mut path) = self.by_its_exponent(c, e) else {
        let step = |(less, j): (P, N), &k: &N| {
        let to = self.ends_of(then).0;
        let ty = self.ty(says);
        Ok(all.iter().any(by_the_class) || self.exponents_apart(&all)?)
        Ok(false)
        Ok(None)
        self.by(k, &at, Of::Path(a, b))
        self.by_its_own_form(n)
        self.know_an_order(one, n, by);
        self.numeral(n)?.to_i128()
        self.open_by(n, path);
        self.products.opened_to.insert(n, path);
        self.products.powers.push(n);
        self.see_and_join(path);
        self.trans(&[first, then])
        Some(down.iter().rev().fold((first, last), step).0)
        true
        true
        while let Some(&k) = down.last().filter(|_| down.len() <= FACTORS) {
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
        } else if !self.how.means.exponents {
        };
        };
        };
        };
        };
    /// A late means. Whether anything was added.
    /// A numeral's power at a successor is opened at once; all else waits for its means.
    /// A theorem of `arith` at these numbers, as a path.
    /// exponent.
    /// numeral (`Ok`), or a split is asked for on a number that it names, which has few values or, under `Means::widest`, the value 0.
    /// Opens the power, once, by the form of `e`, which is the same as its exponent.
    /// Relates two powers of one base whose exponents differ by a small number. If they only may, a case is asked for, once for each
    /// The next case for which `exponents_apart` asks. Else, for a numeral's power with a wrong value: its exponent is proved to be a
    /// The path from `c ^ e` to what it is by the form of `e`.
    /// The path from the power along `by`, which begins at its exponent, and on along `then`.
    /// Whether anything was added.
    fn at_the_exponent(&mut self, n: N, by: P, then: P) -> P {
    fn base_and_exponent(&self, n: N) -> (N, N) {
    fn by_its_exponent(&mut self, c: N, e: N) -> Option<P> {
    fn by_its_own_form(&mut self, n: N) -> bool {
    fn by_path(&mut self, k: K, at: &[N], [a, b]: [N; 2]) -> P {
    fn exponents_apart(&mut self, all: &[N]) -> Try<bool> {
    fn open_by(&mut self, n: N, path: P) {
    fn opened(&mut self, n: N, e: N) -> bool {
    fn small(&self, n: N) -> Option<i128> {
    pub fn a_small_exponent(&mut self) -> Try<Option<Result<(), Split>>> {
    pub fn late_powers(&mut self) -> Try<bool> {
    pub fn take_in_a_power(&mut self, n: N) -> bool {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Powers, opened to products by the form of their exponents.
/// `c ^ (a + b)` with a numeral `a` is opened only if `c ^ a` has no more bits than about this.
/// How many factors are taken out of a power at a time.
/// Powers of one base are related if their exponents differ by no more; a number up to this has few values.
const APART: i128 = 8;
const BITS: i128 = 4_096;
const FACTORS: usize = 3;
impl Search<'_, '_, '_> {
use crate::int::Int;
use crate::omega::kit::K;
use super::proof::{Of, P};
use super::splits::Split;
use super::terms::{Head, N};
use super::{Search, Try};
}
