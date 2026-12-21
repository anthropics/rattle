// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How directly a term connects to the goal: through equal terms, parts and wholes, and the two sides of an order.

use super::Search;
use super::says::{Says, St};
use super::search::{Goal, UNROLLS};
use super::terms::{Head, N};
use antt_values::Map;

/// The distance of a term that has no connection.
pub const FAR: u32 = u32::MAX;

/// The distances as of the last walk from the goal.
#[derive(Default)]
pub struct Distances {
    /// the part of the goal, and whether recursions were being unrolled
    from: Option<(St, bool)>,
    /// how many terms had been read
    read: usize,
    of: Vec<u32>,
}

impl Search<'_, '_, '_> {
    /// The sides of the orders and equations inside the statement, and the types known only as a whole.
    pub fn sides_named(&mut self, it: St) -> Vec<N> {
        let (mut todo, mut all, mut left) = (vec![it], Vec::new(), 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            match self.says(it) {
                Says::Le(a, b) | Says::Eq(a, b) => all.extend([a, b]),
                Says::Opaque => all.push(self.type_term(it)),
                _ => todo.extend(self.inner(it)),
            }
        }
        all
    }

    /// The least of these terms' distances.
    pub fn distance(&mut self, goal: Goal, of: &[N]) -> u32 {
        let (it, from) = (&self.distances, (goal.part, self.way.stage.0 == UNROLLS));
        if it.from != Some(from) || of.iter().any(|n| n.0 as usize >= it.read) {
            self.walk_from(from);
        }
        let all = of.iter().map(|n| self.distances.of[n.0 as usize]);
        all.min().unwrap_or(FAR)
    }
