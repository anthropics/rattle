










                    .collect()
                    .iter()
                    .iter()
                    .map(each)
                    .map(each),
                    .zip((0..len).rev())
                    None => 0,
                    Some(it) => u64::from(el.m.name(&it.name).0) << 2 | 2 | u64::from(it.instance),
                ((it != 0).then_some(Implicit { name, instance }), left)
                (ROWS + 2 * u64::from(g.0) + what, DefId(id), Held::NONE),
                find,
                let (name, instance) = (Name((it >> 2) as u32), it & 1 == 1);
                let each = |it: &Option<rows::Implicit>| match it {
                let written = row.telescope.iter().rposition(Option::is_some);
                row.telescope[..written.map_or(0, |k| k + 1)]
                self,
                self.m.of_items.words[words]
                Some(id)
                |el| el.m,
                };
            )
            );
            0 => (None, 0),
            1.. if skip <= self.skeletons.places[at as usize - 1].1 => at + skip,
            [from, el.m.of_items.words.len()].map(|n| n as u64)
            _ => (self.skeletons.places[at as usize - 1].0, self.past(at, 1)),
            _ => 0,
            _ => None,
            all.extend(
            el.m.of_items.words.extend(found);
            first
            Kernel::Con(it) => Some(it.data),
            Kernel::Def(id) | Kernel::Sealed(id) | Kernel::Field(id) | Kernel::Record(id) => {
            Kernel::Sort(it) => Some(it.data),
            let (all, len) = (&mut self.skeletons.places, words.len() as u32);
            let each = |(&it, left): (&u64, u32)| {
            let first = if len == 0 { 0 } else { narrow(all.len() + 1) };
            let found = antt_tree::looks::blindly(el, |el| &mut el.looks, |el| find(el, row));
            let from = el.m.of_items.words.len();
            let words = self.of_row(0, g, |el, row| {
            of_item(
            return 0;
            self.skeletons.of_rows.insert(g, first);
            }
            });
            };
        &mut self,
        .and_then(|id| {
        .unwrap_or_else(|| find(self, Held::NONE));
        all.extend(places.iter().copied().zip(left));
        find: impl Fn(&mut Self, &Row) -> Vec<u64> + Copy,
        first
        from as usize..to as usize
        g: Item,
        let (all, left) = (&mut self.skeletons.places, (0..=last as u32).rev());
        let [from, to] = match row.kernel {
        let all = &self.skeletons.places;
        let find = |el: &mut Self, _| {
        let first = known.unwrap_or_else(|| {
        let first = narrow(all.len() + 1);
        let from = (at as usize).checked_sub(1);
        let known = self.skeletons.of_rows.get(&g).copied();
        let row = self.looks.row(g);
        let run = from.map_or(&all[..0], |k| &all[k..=k + all[k].1 as usize]);
        let Some(last) = places.iter().rposition(Option::is_some) else {
        match at {
        match at {
        run.iter().map(|it| it.0)
        self
        self.of_rows = crate::drive::emptied(self.of_rows);
        self.past(first, skip)
        self.places.clear();
        what: u64,
        }
        }
        }
        })
        });
        };
        };
    #[inline]
    ) -> Range<usize> {
    /// `what`: the question's number, 0 for skeletons and 1 for heads.
    /// `⦃x⦄`
    /// All the places up to the last implicit one.
    /// each place, and how many of its skeleton follow it
    /// That of the row's telescope, past so many places.
    /// The first place, and the rest.
    /// The places after so many.
    /// What `find` reads off a row, where the machine keeps words. A row is never made anew for one item of the kernel's.
    of_rows: Map<Item, u32>,
    places: Vec<(Option<Implicit>, u32)>,
    pub fn again(mut self) -> Skeletons {
    pub fn of_row(
    pub fn past(&self, at: u32, skip: u32) -> u32 {
    pub fn place(&self, at: u32) -> (Option<Implicit>, u32) {
    pub fn places(&self, at: u32) -> impl Iterator<Item = Option<Implicit>> + Clone {
    pub fn skeleton(&mut self, places: &[Option<Implicit>]) -> u32 {
    pub fn skeleton_of_row(&mut self, g: Item, skip: u32) -> u32 {
    pub instance: bool,
    pub name: Name,
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! is implicit.
//! Skeletons: which leading places of a declared type are implicit (s4 §4.11). A handle names the places from one on; 0 if none of them
impl El<'_, '_> {
impl Skeletons {
pub struct Implicit {
pub struct Skeletons {
use antt_tree::Item;
use antt_tree::rows::{self, Kernel, Row};
use antt_values::hash::Map;
use antt_values::kept::{ROWS, of_item};
use antt_values::{DefId, Held, Name, narrow};
use crate::El;
use std::ops::Range;
}
}
}
}
