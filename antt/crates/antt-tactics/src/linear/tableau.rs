// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lemke's dual simplex method in exact arithmetic, with Gomory's lexicographic rule: the least point at which rows hold over the
//! fractions, or a clash. Points are ordered by their last variable first, so the earliest variables carry what has to be carried.
//!
//! A *column* is a variable, or from `vars` on the value of a row. Only basic variables have a line in the tableau: a row is looked at
//! when one of its variables has moved, and taken in when it fails. So a row that never fails costs next to nothing.

use super::Constraint;
use crate::int::Int;
use std::borrow::Cow;
use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;
use std::rc::Rc;

/// The units of work in a step, and those of one product of short numbers.
pub const STEP: u64 = 256;
/// The units in which the means of the search get their shares.
pub const TURN: u64 = 64;
const PRODUCT: u64 = 8;
const NONE: u32 = u32::MAX;
/// From so many doubtful rows on, their order is looked to.
const MANY: usize = 24;

pub struct Stop;
pub type Go<T = ()> = Result<T, Stop>;
pub type Terms = Vec<(usize, Int)>;

/// What is left of the budget, in units, and what long numbers have taken.
pub struct Work {
    pub left: u64,
    pub long: u64,
}

impl Work {
    #[inline]
    pub fn pay(&mut self, units: u64) -> Go {
        let left = self.left.checked_sub(units);
        self.left = left.unwrap_or(0);
        left.map(drop).ok_or(Stop)
    }

    /// What `work` gives within so many units.
    pub fn within<T>(&mut self, share: u64, work: impl FnOnce(&mut Work) -> Go<T>) -> Option<T> {
        let kept = self.left.saturating_sub(share);
        self.left -= kept;
        let done = work(self).ok();
        self.left += kept;
        done
    }

    /// For a product, a quotient or a common divisor of the two, before it is made.
    #[inline]
    pub fn product(&mut self, a: &Int, b: &Int) -> Go {
        let long = match (a.words() as u64, b.words() as u64) {
            (1, 1) => 0,
            (a, b) => (a + 2) * (b + 2),
        };
        self.long += long.min(self.left);
        self.pay(PRODUCT + long)
    }

    #[inline]
    pub fn times(&mut self, a: &Int, b: &Int) -> Go<Int> {
        match a.to_i128() {
            Some(1) => self.pay(3 + b.words() as u64).map(|()| b.clone()),
            Some(-1) => self.pay(3 + b.words() as u64).map(|()| -b),
            _ => self.product(a, b).map(|()| a * b),
        }
    }

    pub fn gcd(&mut self, a: &Int, b: &Int) -> Go<Int> {
        if a.is_one() || b.is_one() {
            return Ok(Int::ONE);
        }
        let rounds = if a.words() + b.words() > 2 { 6 } else { 2 };
        (0..rounds).try_for_each(|_| self.product(a, b))?;
        Ok(a.gcd(b))
    }

    fn lcm(&mut self, a: &Int, b: &Int) -> Go<Int> {
        let g = self.gcd(a, b)?;
        self.times(a, &b.div_exact(&g))
    }

    /// `m·a + k·b`, of sorted terms, without the term at `but`.
    pub fn mixed(
        &mut self,
        (m, a): (&Int, &[(usize, Int)]),
        (k, b): (&Int, &[(usize, Int)]),
        but: usize,
    ) -> Go<Terms> {
        let (mut all, mut rest) = (Vec::with_capacity(a.len() + b.len()), a.iter().peekable());
        for (x, of_b) in b {
            while let Some(it) = rest.next_if(|it| it.0 < *x) {
                all.extend((it.0 != but).then_some((it.0, self.times(m, &it.1)?)));
            }
            let mut sum = self.times(k, of_b)?;
            if let Some(it) = rest.next_if(|it| it.0 == *x) {
                sum = &sum + &self.times(m, &it.1)?;
            }
            all.extend((!sum.is_zero() && *x != but).then_some((*x, sum)));
        }
        for it in rest.filter(|it| it.0 != but) {
            all.push((it.0, self.times(m, &it.1)?));
        }
        Ok(all)
    }
}

pub fn at(terms: &[(usize, Int)], x: usize) -> Option<&Int> {
    let place = terms.binary_search_by_key(&x, |it| it.0);
    place.ok().map(|k| &terms[k].1)
}

/// `d` times a number is `c + Σ k·column`; `d` is above 0, and all columns stand at 0.
#[derive(Clone)]
pub struct Line {
    pub d: Int,
    pub c: Int,
    a: Terms,
}

impl Line {
    pub fn whole(c: Int) -> Line {
        let (d, a) = (Int::ONE, Vec::new());
        Line { d, c, a }
    }

    fn at(&self, column: usize) -> Option<&Int> {
        at(&self.a, column)
    }

    /// With `by` put for the column, of which it has `k`.
    fn with(&self, column: usize, k: &Int, by: &Line, work: &mut Work) -> Go<Line> {
        work.pay(16)?;
        let g = work.gcd(&by.d, k)?;
        let (m, k) = (by.d.div_exact(&g), k.div_exact(&g));
        let c = &work.times(&m, &self.c)? + &work.times(&k, &by.c)?;
        let a = work.mixed((&m, &self.a), (&k, &by.a), column)?;
        let d = work.times(&m, &self.d)?;
        Line { d, c, a }.lowest(work)
    }

    /// In lowest terms.
    fn lowest(mut self, work: &mut Work) -> Go<Line> {
        let mut g = work.gcd(&self.d, &self.c)?;
        let mut parts = Vec::with_capacity(if g.is_one() { 0 } else { self.a.len() });
        while !g.is_one()
            && let Some((_, k)) = self.a.get(parts.len())
        {
            work.product(k, &g)?;
            let part = k.div_floor(&g);
            if work.times(&g, &part)? == *k {
                parts.push(part);
            } else {
                g = work.gcd(&g, k)?;
                parts.clear();
            }
        }
        (self.a.iter_mut().zip(parts)).for_each(|(it, part)| it.1 = part);
        (self.d, self.c) = (self.d.div_exact(&g), self.c.div_exact(&g));
        Ok(self)
    }

    fn add(&mut self, column: usize, k: &Int) {
        match self.a.binary_search_by_key(&column, |it| it.0) {
            Ok(j) => {
                self.a[j].1 = &self.a[j].1 + k;
                if self.a[j].1.is_zero() {
                    self.a.remove(j);
                }
            }
            Err(j) => self.a.insert(j, (column, k.clone())),
        }
    }
}

/// The basic variables in order, with their lines.
pub type Basis = Vec<(usize, Rc<Line>)>;

pub struct Tableau<'a> {
    vars: usize,
    given: &'a [Constraint],
    /// rows that are numbered after the given ones, and those of them that are in force
    pub more: Vec<Constraint>,
    pub in_force: Vec<usize>,
    pub basis: Basis,
    /// of each variable: its place among the lines; where the list of the given rows that name it begins
    place: Vec<u32>,
    from: Vec<u32>,
    named_in: Vec<u32>,
    /// the given rows that may fail: the lightest first, and of those the one that asks most
    doubtful: BinaryHeap<Reverse<(u32, i128, u32)>>,
    is_doubtful: Vec<bool>,
    /// rows that wait for one that moves a variable of theirs, and of each row whether it has waited
    waiting: Vec<usize>,
    has_waited: Vec<bool>,
    /// The equations that were taken in. They have no column, since they stay at 0: a clash finds their factors from `steps`.
    equations: Vec<usize>,
    steps: Vec<Step>,
}

/// An equation without the leading variables of those before it: `m` times the given one, and so many times each of those.
struct Step {
    lead: usize,
    a: Terms,
    m: Int,
    less: Terms,
}

impl<'a> Tableau<'a> {
    pub fn new(given: &'a [Constraint], vars: usize, work: &mut Work) -> Go<Self> {
        let mut from = vec![0; vars + 2];
        let all = || {
            given
                .iter()
                .zip(0..)
                .flat_map(|(row, i)| row.a.iter().map(move |it| (it.0, i)))
        };
        all().for_each(|(x, _)| from[x + 2] += 1);
        (2..from.len()).for_each(|x| from[x] += from[x - 1]);
        let mut named_in = vec![0; from[vars + 1] as usize];
        work.pay(named_in.len() as u64 + 2 * given.len() as u64 + vars as u64 / 8)?;
        for (x, i) in all() {
            named_in[from[x + 1] as usize] = i;
            from[x + 1] += 1;
        }
        let mut it = Tableau {
            vars,
            given,
            more: Vec::new(),
            in_force: Vec::new(),
            basis: Vec::new(),
            place: vec![NONE; vars],
            from,
            named_in,
            doubtful: BinaryHeap::new(),
            is_doubtful: vec![false; given.len()],
            waiting: Vec::new(),
            has_waited: vec![false; given.len()],
            equations: Vec::new(),
            steps: Vec::new(),
        };
        for (i, row) in given.iter().enumerate() {
            if row.c.is_neg() || row.eq && !row.c.is_zero() {
                it.doubt(i);
            }
        }
        Ok(it)
    }

    pub fn row(&self, i: usize) -> &Constraint {
        (self.given.get(i)).unwrap_or_else(|| &self.more[i - self.given.len()])
    }

    /// The given rows that name the variable.
    pub fn naming(&self, x: usize) -> impl Iterator<Item = usize> {
        let all = &self.named_in[self.from[x] as usize..self.from[x + 1] as usize];
        all.iter().map(|&i| i as usize)
    }

    fn weight(&self, i: usize) -> u32 {
        let row = &self.given[i];
        let words = (row.a.iter()).fold(row.c.words(), |sum, it| sum + 4 * it.1.words() - 3);
        words.min(NONE as usize) as u32
    }

    fn doubt(&mut self, i: usize) {
        if !std::mem::replace(&mut self.is_doubtful[i], true) {
            let short = self.given[i].c.to_i128().unwrap_or(0).min(0);
            self.doubtful
                .push(Reverse((self.weight(i), short, i as u32)));
        }
    }

    /// Goes back to a basis at which all given rows held.
    pub fn take_up(&mut self, basis: Basis, work: &mut Work) -> Go {
        work.pay(2 * (basis.len() + self.basis.len()) as u64)?;
        (self.basis.iter()).for_each(|it| self.place[it.0] = NONE);
        (basis.iter().zip(0..)).for_each(|(it, k)| self.place[it.0] = k);
        (self.doubtful.drain()).for_each(|it| self.is_doubtful[it.0.2 as usize] = false);
        self.waiting.clear();
        self.basis = basis;
        Ok(())
    }

    pub fn line(&self, x: usize) -> Option<&Line> {
        Some(&*self.basis.get(self.place[x] as usize)?.1)
    }

    /// The value of `c + Σ k·x` at the point, as a numerator and a denominator. `c` is not copied if no variable has moved.
    pub fn value<'c>(
        &self,
        c: &'c Int,
        a: &[(usize, Int)],
        work: &mut Work,
    ) -> Go<(Cow<'c, Int>, Int)> {
        self.along(c, a, None, work)
    }

    /// The same; or with the rate at which each basic variable changes along the column in place of its value.
    fn along<'c>(
        &self,
        c: &'c Int,
        a: &[(usize, Int)],
        column: Option<usize>,
        work: &mut Work,
    ) -> Go<(Cow<'c, Int>, Int)> {
        let (mut n, mut d) = (Cow::Borrowed(c), Int::ONE);
        work.pay(2 + a.len() as u64)?;
        for (x, k) in a {
            let Some(line) = self.line(*x) else { continue };
            let its = column.map_or(Some(&line.c), |it| line.at(it));
            let Some(its) = its.filter(|it| !it.is_zero()) else {
                continue;
            };
            let mut more = work.times(k, its)?;
            if line.d != d {
                let g = work.gcd(&line.d, &d)?;
                let m = line.d.div_exact(&g);
                more = work.times(&more, &d.div_exact(&g))?;
                (n, d) = (Cow::Owned(work.times(&n, &m)?), work.times(&d, &m)?);
            }
            work.pay(n.words() as u64)?;
            n = Cow::Owned(&*n + &more);
        }
        Ok((n, d))
    }

    pub fn is_a_fraction(&self, a: &[(usize, Int)], work: &mut Work) -> Go<bool> {
        let broken = |it: &&(usize, Int)| self.line(it.0).is_some_and(|it| !it.d.is_one());
        work.pay(a.len() as u64)?;
        let a = Vec::from_iter(a.iter().filter(broken).cloned());
        let (n, d) = self.value(&Int::ZERO, &a, work)?;
        work.product(&n, &d).map(|()| !n.rem_euclid(&d).is_zero())
    }

    /// If the row fails: whether its value has to rise.
    fn fails(&self, i: usize, work: &mut Work) -> Go<Option<bool>> {
        let row = self.row(i);
        let n = self.value(&row.c, &row.a, work)?.0;
        Ok((n.is_neg() || row.eq && n.is_pos()).then_some(n.is_neg()))
    }
