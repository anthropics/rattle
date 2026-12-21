// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Coordinates for the whole numbers at which the equations hold: forms in the variables on which a search can branch.

use super::tableau::{Go, Terms, Work, at, collected};
use crate::int::Int;

#[derive(Clone, Copy, PartialEq)]
pub enum Is {
    Free,
    /// by an equation
    Fixed,
    /// it takes finitely many values
    Bounded,
    /// it takes one
    Known,
}

/// A change of variables that whole numbers survive in both directions. Variables and coordinates are both numbered by places in `vars`.
pub struct Lattice {
    pub vars: Vec<usize>,
    /// each variable, by the coordinates that are not fixed
    pub of: Vec<(Int, Terms)>,
    /// each coordinate that is not fixed, by the variables
    pub forms: Vec<Terms>,
    pub is: Vec<Is>,
}

impl Lattice {
    /// `vars` is sorted.
    pub fn new(vars: Vec<usize>) -> Lattice {
        let unit = |k| vec![(k, Int::ONE)];
        Lattice {
            of: (0..vars.len()).map(|k| (Int::ZERO, unit(k))).collect(),
            forms: vars.iter().map(|&x| unit(x)).collect(),
            is: vec![Is::Free; vars.len()],
            vars,
        }
    }

    /// `c + Σ k·x` by the coordinates.
    pub fn by_coordinates(&self, c: &Int, a: &[(usize, Int)], work: &mut Work) -> Go<(Int, Terms)> {
        let (mut c, mut all) = (c.clone(), Vec::new());
        for (x, k) in a {
            let (its, terms) = &self.of[self
                .vars
                .binary_search(x)
                .expect("a variable of the lattice")];
            c = &c + &work.times(k, its)?;
            for (y, times) in terms {
                all.push((*y, work.times(k, times)?));
            }
        }
        Ok((c, collected(all)))
    }

    /// `Σ k·y` by the variables.
    pub fn by_variables(&self, a: &[(usize, Int)], work: &mut Work) -> Go<Terms> {
        let mut all = Vec::new();
        for (y, k) in a {
            for (x, times) in &self.forms[*y] {
                all.push((*x, work.times(k, times)?));
            }
        }
        Ok(collected(all))
    }

    /// The coordinate `p` becomes `p + Σ q·y`.
    pub fn shear(&mut self, p: usize, q: &[(usize, Int)], work: &mut Work) -> Go {
        let more = self.by_variables(q, work)?;
        self.forms[p] = work.mixed((&Int::ONE, &self.forms[p]), (&Int::ONE, &more), usize::MAX)?;
        work.pay(2 * self.of.len() as u64)?;
