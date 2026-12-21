// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sets of numbers that share their lower parts, so that a set which grows or shrinks at its top costs a cell.

use antt_values::Map;

/// A set is a number: 0 is empty, and any other is a cell, with the greatest member and the set of the others.
#[derive(Default)]
pub struct Sets {
    cells: Vec<(u32, u32)>,
    known: Map<u64, u32>,
    unions: Map<u64, u32>,
    /// items of work that have not been paid for
    pub owed: u64,
}

fn pair(a: u32, b: u32) -> u64 {
    u64::from(a) << 32 | u64::from(b)
}

impl Sets {
    /// How many sets there are beside the empty one.
    pub fn len(&self) -> usize {
        self.cells.len()
    }

    pub fn bytes(&self) -> usize {
        self.cells.len() * 40 + self.unions.len() * 24
    }

    pub fn cell(&self, set: u32) -> Option<(u32, u32)> {
        Some(self.cells[set.checked_sub(1)? as usize])
    }

    /// The greatest first.
    pub fn members(&self, set: u32) -> impl Iterator<Item = u32> {
        std::iter::successors(self.cell(set), |it| self.cell(it.1)).map(|it| it.0)
    }

    /// `greatest` is above all members of `rest`.
    pub fn over(&mut self, greatest: u32, rest: u32) -> u32 {
        *self.known.entry(pair(greatest, rest)).or_insert_with(|| {
            self.owed += 3;
            self.cells.push((greatest, rest));
            self.cells.len() as u32
