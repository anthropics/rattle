









                    *its = &*its - &(&times * &k.abs());
                    .filter(|it| it.0 == p);
                    .flat_map(|it| &mut it.1)
                    .iter_mut()
                    .of
                    it.1 = -&it.1;
                    let times = -(-&*its).div_round(&k.abs());
                    q.push((*y, if k.is_neg() { -times } else { times }));
                    work.product(its, &k)?;
                    work.product(its, &k)?;
                *c = &*c + &work.times(&terms.remove(j).1, &value)?;
                *terms = work.mixed((&Int::ONE, terms), (&-k, q), usize::MAX)?;
                .binary_search(x)
                .expect("a variable of the lattice")];
                .vars
                all.push((*x, work.times(k, times)?));
                all.push((*y, work.times(k, times)?));
                for it in of.chain(&mut self.forms[p]).filter(|_| k.is_neg()) {
                if last || self.is[*y] == Is::Free {
                let of = self
                return Ok(None);
                return Ok(Some((p, k.abs())));
                self.shear(p, &q, work)?;
                }
                }
            // (among the least, the one with the shortest form)
            a.retain(|it| !it.1.is_zero());
            c = &c + &work.times(k, its)?;
            else {
            for (x, times) in &self.forms[*y] {
            for (y, its) in a.iter_mut().filter(|it| it.0 != p) {
            for (y, times) in terms {
            forms: vars.iter().map(|&x| unit(x)).collect(),
            if !q.is_empty() {
            if last {
            if let Ok(j) = terms.binary_search_by_key(&p, |it| it.0) {
            if let Some(k) = at(terms, p) {
            is: vec![Is::Free; vars.len()],
            let (its, terms) = &self.of[self
            let (last, Some((p, k))) = (free.clone().count() == 1, free.min_by_key(size).cloned())
            let free = a.iter().filter(|it| self.is[it.0] == Is::Free);
            let mut q = Vec::new();
            let size = |it: &&(usize, Int)| (it.1.abs(), self.forms[it.0].len(), usize::MAX - it.0);
            of: (0..vars.len()).map(|k| (Int::ZERO, unit(k))).collect(),
            q.retain(|it| !it.1.is_zero());
            return Ok(None);
            return self.by_variables(&a, work).map(Some);
            vars,
            }
            }
            }
            }
            }
            }
            }
            };
        (a.iter_mut()).for_each(|it| it.1 = it.1.div_exact(&g));
        (self.is[p], self.forms[p]) = (Is::Fixed, Vec::new());
        for (_, terms) in &mut self.of {
        for (c, terms) in &mut self.of {
        for (x, k) in a {
        for (y, k) in a {
        if !c.rem_euclid(&g).is_zero() {
        if g.is_zero() {
        Lattice {
        let (c, mut a) = self.by_coordinates(c, a, work)?;
        let (mut c, mut all) = (c.clone(), Vec::new());
        let (p, unit) = self.isolate(a, work)?.expect("a free coordinate");
        let g = (a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        let more = self.by_variables(q, work)?;
        let mut all = Vec::new();
        let unit = |k| vec![(k, Int::ONE)];
        let value = &-&c.div_exact(&g) * &unit;
        loop {
        Ok(())
        Ok((c, collected(all)))
        Ok(collected(all))
        Ok(None)
        self.forms[p] = work.mixed((&Int::ONE, &self.forms[p]), (&Int::ONE, &more), usize::MAX)?;
        work.pay(2 * self.of.len() as u64)?;
        work.pay(2 * self.of.len() as u64)?;
        work.product(&c, &g)?;
        }
        }
        }
        }
        }
        }
        }
        }
    /// `c + Σ k·x` by the coordinates.
    /// `vars` is sorted.
    /// `Σ k·y` by the variables.
    /// by an equation
    /// Changes the free coordinates, by Euclid's steps, until the form names one of them at most: that one, with its coefficient `k`,
    /// each coordinate that is not fixed, by the variables
    /// each variable, by the coordinates that are not fixed
    /// it takes finitely many values
    /// it takes one
    /// Takes the equation in. If no whole numbers satisfy it beside those before: a form whose value it makes a fraction.
    /// The coordinate `p` becomes `p + Σ q·y`.
    /// which is above 0. All others are above `-k / 2` and at most `k / 2`.
    Bounded,
    Fixed,
    Free,
    Known,
    pub fn by_coordinates(&self, c: &Int, a: &[(usize, Int)], work: &mut Work) -> Go<(Int, Terms)> {
    pub fn by_variables(&self, a: &[(usize, Int)], work: &mut Work) -> Go<Terms> {
    pub fn isolate(&mut self, mut a: Terms, work: &mut Work) -> Go<Option<(usize, Int)>> {
    pub fn new(vars: Vec<usize>) -> Lattice {
    pub fn shear(&mut self, p: usize, q: &[(usize, Int)], work: &mut Work) -> Go {
    pub fn solve(&mut self, c: &Int, a: &[(usize, Int)], work: &mut Work) -> Go<Option<Terms>> {
    pub forms: Vec<Terms>,
    pub is: Vec<Is>,
    pub of: Vec<(Int, Terms)>,
    pub vars: Vec<usize>,
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Coordinates for the whole numbers at which the equations hold: forms in the variables on which a search can branch.
/// A change of variables that whole numbers survive in both directions. Variables and coordinates are both numbered by places in `vars`.
impl Lattice {
pub enum Is {
pub struct Lattice {
use crate::int::Int;
use super::tableau::{Go, Terms, Work, at, collected};
}
}
}
