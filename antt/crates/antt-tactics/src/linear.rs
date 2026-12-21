










        let all = self.blocks.iter().flat_map(|it| &it.clash);
        let mut used = Vec::from_iter(all.map(|it| it.0).filter(|&it| it < self.given));
        used
        used.dedup();
        used.sort_unstable();
    #[allow(dead_code, reason = "for a caller that counts long arithmetic apart")]
    /// (Farkas).
    /// a point that satisfies all, by variable
    /// each an inequality, with the block that refutes its denial
    /// Facts with their factors, which are above 0 but for an equation's. The sum has no coefficient above 0, and a constant below 0
    /// how many constraints were given
    /// the steps ran out
    /// Which given constraints stand in a clash, the lowest number first.
    pub a: Vec<(usize, Int)>,
    pub blocks: Vec<Block>,
    pub c: Int,
    pub claims: Vec<(Constraint, usize)>,
    pub clash: Vec<(usize, Int)>,
    pub eq: bool,
    pub fn rows_used(&self) -> Vec<usize> {
    pub given: usize,
    pub long: u64,
    pub steps: u64,
    Refuted(Refutation),
    simplex::decide(all, vars, most)
    Stopped,
    Values(Vec<Int>),
    }
#[cfg(test)]
#[derive(Clone, Copy, Default, Debug)]
#[derive(Clone, Default, Debug)]
#[derive(Clone, Default, Debug)]
#[derive(Clone, Hash, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The decision procedure: linear equations and inequalities with whole coefficients, over unknowns from 0 up.
///
/// `c + Σ k·x ≥ 0`, or `= 0` if `eq`. `a` has the variables `x` in rising order, each with a coefficient `k` other than 0.
/// Decides the constraints, whose variables are below `vars`, within `most` steps. The caller pays what was spent, and is to count
/// Facts are numbered as on a stack: first the given constraints, then one number for each claim of the blocks on the way down.
/// In the block that proves a claim its number stands for the denial, `-row - 1 ≥ 0`; after it, for the claim.
/// the rows that it hands over: a first look at each is not in it.
/// What a question took: steps in all, and those of them that went into long numbers.
/// Why the constraints cannot all hold. The first block refutes them.
impl Refutation {
mod front;
mod lattice;
mod narrow;
mod reduce;
mod simplex;
mod tableau;
mod tests;
pub enum Answer {
pub fn decide(all: &[Constraint], vars: usize, most: u64) -> (Answer, Spent) {
pub struct Block {
pub struct Constraint {
pub struct Refutation {
pub struct Spent {
use crate::int::Int;
}
}
}
}
}
}
}
