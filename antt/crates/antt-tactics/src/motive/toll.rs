// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The price of a search for tied occurrences, in checks: as many as it would take to mend each refused part by trial, though `tied` finds the cure directly.
//! So a large and tangled goal runs out of steps early, and `rw` goes on to read the calls as they are written, which leaves the shorter goal.

/// A part of the goal that the type check refused, and how it was mended. Occurrences go by their numbers.
pub(super) struct Mended {
    /// the free occurrences in it, and how many in it were tied already
    pub shows: Vec<u32>,
    pub tied_before: u64,
    /// each of the two values that were compared holds an occurrence
    pub on_both_sides: bool,
    /// the cure: pairs that have to move together, and those that have to be the term
    pub joined: Vec<[u32; 2]>,
    pub tied: Vec<u32>,
}

pub(super) struct Toll {
    /// each with a mark: its occurrences may no longer be joined on trust
    parts: Vec<(Mended, bool)>,
    /// for each occurrence, another of its group, or itself if it stands for the group; and for each group, the parts that joined it on trust
    with: Vec<u32>,
    trusted: Vec<Vec<usize>>,
}

impl Toll {
    pub fn new(n: u32) -> Toll {
        Toll {
            parts: Vec::new(),
            with: (0..n).collect(),
            trusted: vec![Vec::new(); n as usize],
        }
    }

    /// The checks for one more part. A part with occurrences on both sides first joins them all on trust. If such a group turns out to be tied, all parts
    /// are priced again from the first, and those that joined it try each way of grouping. Each new start marks a part, so this ends.
    /// `goes_on`: some occurrence is still free; else there is nothing to begin again for.
    pub fn of(&mut self, part: Mended, goes_on: bool) -> u64 {
        self.parts.push((part, false));
        let (mut all, mut from) = (0u64, self.parts.len() - 1);
        while from < self.parts.len() {
            let (checks, wrong) = self.trial(from);
            all = all.saturating_add(checks);
            from += 1;
            if goes_on && !wrong.is_empty() {
                wrong.into_iter().for_each(|k| self.parts[k].1 = true);
                (self.with.iter_mut().zip(0..)).for_each(|(it, k)| *it = k);
                self.trusted.iter_mut().for_each(Vec::clear);
                from = 0;
            }
        }
        all
    }

    fn group(&self, mut k: u32) -> u32 {
        while self.with[k as usize] != k {
            k = self.with[k as usize];
        }
        k
    }
