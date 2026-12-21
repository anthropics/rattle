// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The decision procedure: linear equations and inequalities with whole coefficients, over unknowns from 0 up.

mod front;
mod lattice;
mod narrow;
mod reduce;
mod simplex;
mod tableau;

use crate::int::Int;

/// `c + Σ k·x ≥ 0`, or `= 0` if `eq`. `a` has the variables `x` in rising order, each with a coefficient `k` other than 0.
#[derive(Clone, Hash, PartialEq, Eq, Debug)]
pub struct Constraint {
    pub c: Int,
    pub a: Vec<(usize, Int)>,
    pub eq: bool,
}

pub enum Answer {
    Refuted(Refutation),
    /// a point that satisfies all, by variable
    Values(Vec<Int>),
    /// the steps ran out
    Stopped,
}

/// Why the constraints cannot all hold. The first block refutes them.
///
/// Facts are numbered as on a stack: first the given constraints, then one number for each claim of the blocks on the way down.
/// In the block that proves a claim its number stands for the denial, `-row - 1 ≥ 0`; after it, for the claim.
#[derive(Clone, Default, Debug)]
pub struct Refutation {
    /// how many constraints were given
    pub given: usize,
    pub blocks: Vec<Block>,
