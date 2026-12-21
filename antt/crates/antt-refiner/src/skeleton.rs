// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Skeletons: which leading places of a declared type are implicit (s4 §4.11). A handle names the places from one on; 0 if none of them
//! is implicit.

use crate::El;
use antt_tree::Item;
use antt_tree::rows::{self, Kernel, Row};
use antt_values::hash::Map;
use antt_values::kept::{ROWS, of_item};
use antt_values::{DefId, Held, Name, narrow};
use std::ops::Range;

#[derive(Clone, Copy, PartialEq)]
pub struct Implicit {
    pub name: Name,
    /// `⦃x⦄`
    pub instance: bool,
}

#[derive(Default)]
pub struct Skeletons {
    /// each place, and how many of its skeleton follow it
    places: Vec<(Option<Implicit>, u32)>,
    of_rows: Map<Item, u32>,
}

impl Skeletons {
    pub fn again(mut self) -> Skeletons {
        self.places.clear();
        self.of_rows = crate::drive::emptied(self.of_rows);
        self
    }
}

impl El<'_, '_> {
    pub fn skeleton(&mut self, places: &[Option<Implicit>]) -> u32 {
        let Some(last) = places.iter().rposition(Option::is_some) else {
            return 0;
        };
        let (all, left) = (&mut self.skeletons.places, (0..=last as u32).rev());
        let first = narrow(all.len() + 1);
        all.extend(places.iter().copied().zip(left));
        first
    }

    /// That of the row's telescope, past so many places.
    pub fn skeleton_of_row(&mut self, g: Item, skip: u32) -> u32 {
        let known = self.skeletons.of_rows.get(&g).copied();
        let first = known.unwrap_or_else(|| {
            let words = self.of_row(0, g, |el, row| {
                let each = |it: &Option<rows::Implicit>| match it {
                    Some(it) => u64::from(el.m.name(&it.name).0) << 2 | 2 | u64::from(it.instance),
                    None => 0,
                };
                let written = row.telescope.iter().rposition(Option::is_some);
                row.telescope[..written.map_or(0, |k| k + 1)]
                    .iter()
                    .map(each)
                    .collect()
            });
            let each = |(&it, left): (&u64, u32)| {
                let (name, instance) = (Name((it >> 2) as u32), it & 1 == 1);
                ((it != 0).then_some(Implicit { name, instance }), left)
            };
            let (all, len) = (&mut self.skeletons.places, words.len() as u32);
            let first = if len == 0 { 0 } else { narrow(all.len() + 1) };
            all.extend(
                self.m.of_items.words[words]
