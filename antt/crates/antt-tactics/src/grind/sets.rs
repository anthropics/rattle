











                break a.max(b);
                break a;
                break known;
                return self.all_over(above, rest);
            a = if x.0 >= y.0 { x.1 } else { a };
            above.push(x.0.max(y.0));
            above.push(y);
            at = rest;
            b = if y.0 >= x.0 { y.1 } else { b };
            if a == b {
            if y == x {
            let (Some(x), Some(y)) = (self.cell(a), self.cell(b)) else {
            return rest;
            self.cells.len() as u32
            self.cells.push((greatest, rest));
            self.owed += 3;
            }
            }
            } else if let Some(&known) = self.unions.get(&pair(a.min(b), a.max(b))) {
            };
        (above.into_iter().rev()).fold(rest, |rest, x| self.over(x, rest))
        *self.known.entry(pair(greatest, rest)).or_insert_with(|| {
        if above.is_empty() {
        it
        let (mut a, mut b) = (a, b);
        let (mut above, mut at) = (Vec::new(), set);
        let (whole, mut above) = (pair(a.min(b), a.max(b)), Vec::new());
        let it = self.all_over(above, rest);
        let rest = loop {
        self.cells.len()
        self.cells.len() * 40 + self.unions.len() * 24
        self.owed += 2;
        self.owed += above.len() as u64;
        self.owed += above.len() as u64;
        self.unions.insert(whole, it);
        set
        Some(self.cells[set.checked_sub(1)? as usize])
        std::iter::successors(self.cell(set), |it| self.cell(it.1)).map(|it| it.0)
        while let Some((y, rest)) = self.cell(at).filter(|it| it.0 >= x) {
        }
        }
        })
        };
    /// `greatest` is above all members of `rest`.
    /// How many sets there are beside the empty one.
    /// items of work that have not been paid for
    /// The greatest first.
    cells: Vec<(u32, u32)>,
    fn all_over(&mut self, above: Vec<u32>, rest: u32) -> u32 {
    known: Map<u64, u32>,
    pub fn both(&mut self, a: u32, b: u32) -> u32 {
    pub fn bytes(&self) -> usize {
    pub fn cell(&self, set: u32) -> Option<(u32, u32)> {
    pub fn len(&self) -> usize {
    pub fn members(&self, set: u32) -> impl Iterator<Item = u32> {
    pub fn over(&mut self, greatest: u32, rest: u32) -> u32 {
    pub fn without(&mut self, set: u32, x: u32) -> u32 {
    pub owed: u64,
    u64::from(a) << 32 | u64::from(b)
    unions: Map<u64, u32>,
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Sets of numbers that share their lower parts, so that a set which grows or shrinks at its top costs a cell.
/// A set is a number: 0 is empty, and any other is a cell, with the greatest member and the set of the others.
fn pair(a: u32, b: u32) -> u64 {
impl Sets {
pub struct Sets {
use antt_values::Map;
}
}
}
