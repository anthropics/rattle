// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Powers, opened to products by the form of their exponents.

use super::proof::{Of, P};
use super::splits::Split;
use super::terms::{Head, N};
use super::{Search, Try};
use crate::int::Int;
use crate::omega::kit::K;

/// `c ^ (a + b)` with a numeral `a` is opened only if `c ^ a` has no more bits than about this.
const BITS: i128 = 4_096;
/// How many factors are taken out of a power at a time.
const FACTORS: usize = 3;
/// Powers of one base are related if their exponents differ by no more; a number up to this has few values.
const APART: i128 = 8;

impl Search<'_, '_, '_> {
    fn base_and_exponent(&self, n: N) -> (N, N) {
        (self.kid(n, 0), self.kid(n, 1))
    }

    fn small(&self, n: N) -> Option<i128> {
        self.numeral(n)?.to_i128()
    }

    /// Whether anything was added.
    pub fn take_in_a_power(&mut self, n: N) -> bool {
        self.products.powers.push(n);
        self.by_its_own_form(n)
    }

    /// A numeral's power at a successor is opened at once; all else waits for its means.
    fn by_its_own_form(&mut self, n: N) -> bool {
        let (c, e) = self.base_and_exponent(n);
        let less = (self.numeral(c).filter(|it| it.is_pos())).map(|it| it - &Int::ONE);
        let (step, means) = (self.head(e) == Head::Suc, self.how.means);
        let open = self.numeral(e).is_none();
        let plain = open && self.operation(e) != Some(K::Add);
        if !self.call.for_search {
            let wants = &mut self.met.wants;
            wants.more |= step && less.is_none() && !self.ground;
            wants.exponents |= less.is_some() || !plain || step && self.ground;
            wants.widest |= open;
        }
        let due = means.exponents || step && (means.more || self.numeral(c).is_some());
        let added = due && self.opened(n, e);
        let Some(less) = less.filter(|_| means.exponents && self.products.of_powers.insert((n, n)))
        else {
            return added;
        };
        let (less, one) = (self.numeral_term(&less), self.numeral_term(&Int::ONE));
        let (at, says) = ([less, e].map(|it| self.term(it)), self.order(one, n));
        let ty = self.ty(says);
        let by = self.by(K::PowPos, &at, Of::Type(ty));
        self.know_an_order(one, n, by);
        true
    }

    /// A theorem of `arith` at these numbers, as a path.
    fn by_path(&mut self, k: K, at: &[N], [a, b]: [N; 2]) -> P {
        let at = Vec::from_iter(at.iter().map(|&it| self.term(it)));
        self.by(k, &at, Of::Path(a, b))
    }

    /// The path from `c ^ e` to what it is by the form of `e`.
    fn by_its_exponent(&mut self, c: N, e: N) -> Option<P> {
        let power = |s: &mut Self, k| s.operate(K::Pow, &[c, k]);
        if self.operation(e) == Some(K::Add) {
            let (a, b) = (self.kid(e, 0), self.kid(e, 1));
            let bits = (self.numeral(c)).map_or(0, |it| i128::from(it.bits().div_ceil(8) * 8));
            let cheap = |it| {
                self.small(it)
                    .is_some_and(|k| k <= BITS && bits * k <= BITS)
            };
            ([a, b]
                .iter()
                .all(|&it| self.numeral(it).is_none() || cheap(it)))
            .then_some(())?;
            let (whole, both) = (power(self, e), [power(self, a), power(self, b)]);
            let to = self.operate(K::Mul, &both);
            return Some(self.by_path(K::PowSum, &[c, a, b], [whole, to]));
        }
        // (the exponent and those below it, as far as successors show)
        let mut down = vec![e];
        while let Some(&k) = down.last().filter(|_| down.len() <= FACTORS) {
            down.push(match self.small(k) {
                Some(k @ 1..) if k <= FACTORS as i128 => self.numeral_term(&Int::from(k - 1)),
                None if self.head(k) == Head::Suc => self.kid(k, 0),
                _ => break,
            });
        }
        let last = down.pop()?;
        let (least, one) = (power(self, last), self.numeral_term(&Int::ONE));
        let first = match self.small(last) {
            Some(0) => self.by_path(K::PowNone, &[c], [least, one]),
            _ if down.is_empty() => return None,
            _ => self.refl(least),
        };
        let step = |(less, j): (P, N), &k: &N| {
            let (whole, (power, product)) = (power(self, k), self.ends_of(less));
            let [from, to] = [power, product].map(|it| self.operate(K::Mul, &[c, it]));
            let first = self.by_path(K::PowStep, &[c, j], [whole, from]);
            if from == to {
                return (first, k);
            }
            let then = self.along(from, &[(1, less)], to);
            (self.trans(&[first, then]), k)
        };
        Some(down.iter().rev().fold((first, last), step).0)
    }

    /// Opens the power, once, by the form of `e`, which is the same as its exponent.
