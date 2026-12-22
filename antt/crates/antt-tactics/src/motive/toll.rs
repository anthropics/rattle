









                (self.with.iter_mut().zip(0..)).for_each(|(it, k)| *it = k);
                from = 0;
                self.trusted.iter_mut().for_each(Vec::clear);
                wrong.into_iter().for_each(|k| self.parts[k].1 = true);
            // (joined to a tied occurrence, all of them would be tied)
            all = all.saturating_add(checks);
            from += 1;
            if goes_on && !wrong.is_empty() {
            k = self.with[k as usize];
            let (checks, wrong) = self.trial(from);
            let all = shown.iter().flat_map(|&k| &self.trusted[k as usize]);
            let more = std::mem::take(&mut self.trusted[j.max(k)]);
            parts: Vec::new(),
            return (0, wrong);
            return (2, all.copied().chain([at]).collect());
            return (shown.len() as u64 + part.tied_before + 3, wrong);
            return (ways(shown.len(), tied.len() + joins), wrong);
            row[j] = row[j].saturating_add(row[j - 1].saturating_mul((n - j) as u64));
            self.trusted[j.min(k)].extend(more);
            trusted: vec![Vec::new(); n as usize],
            with: (0..n).collect(),
            }
        (2, wrong)
        (shown.iter()).for_each(|&k| _ = self.joins([shown[0], k]));
        all
        all
        all.dedup();
        all.sort_unstable();
        for j in (1..=steps.min(n - 1)).rev() {
        if !part.on_both_sides {
        if by_ways {
        if j != k {
        if part.tied_before > 0 && !by_ways {
        if tied.is_empty() && !part.joined.iter().any(apart) {
        j != k
        k
        let (by_ways, joined) = (*by_ways || !tied.is_empty(), part.joined.clone());
        let (mut all, mut from) = (0u64, self.parts.len() - 1);
        let (part, by_ways) = &self.parts[at];
        let (shown, tied) = (self.groups(&part.shows), self.groups(&part.tied));
        let [j, k] = [j, k].map(|it| self.group(it) as usize);
        let apart = |&[j, k]: &[u32; 2]| self.group(j) != self.group(k);
        let group = self.group(shown[0]);
        let joins = joined.into_iter().filter(|&it| self.joins(it)).count();
        let mut all = Vec::from_iter(all.iter().map(|&k| self.group(k)));
        let wrong = tied.iter().flat_map(|&k| &self.trusted[k as usize]);
        let wrong = Vec::from_iter(wrong.copied());
        self.parts.push((part, false));
        self.trusted[group as usize].push(at);
        self.with[j.max(k)] = j.min(k) as u32;
        Toll {
        while from < self.parts.len() {
        while self.with[k as usize] != k {
        }
        }
        }
        }
        }
        }
        }
        }
        }
    // (row[j]: the ways to divide n things into n - j classes)
    /// `goes_on`: some occurrence is still free; else there is nothing to begin again for.
    /// are priced again from the first, and those that joined it try each way of grouping. Each new start marks a part, so this ends.
    /// each of the two values that were compared holds an occurrence
    /// each with a mark: its occurrences may no longer be joined on trust
    /// for each occurrence, another of its group, or itself if it stands for the group; and for each group, the parts that joined it on trust
    /// Makes one group of the two; false if they were one already.
    /// The checks for one more part. A part with occurrences on both sides first joins them all on trust. If such a group turns out to be tied, all parts
    /// The checks for part number `at`, and the parts, perhaps itself, whose trust it shows to be wrong.
    /// the cure: pairs that have to move together, and those that have to be the term
    /// the free occurrences in it, and how many in it were tied already
    fn group(&self, mut k: u32) -> u32 {
    fn groups(&self, all: &[u32]) -> Vec<u32> {
    fn joins(&mut self, [j, k]: [u32; 2]) -> bool {
    fn trial(&mut self, at: usize) -> (u64, Vec<usize>) {
    for n in 2..=m + 1 {
    let mut row = vec![0u64; steps + 1];
    parts: Vec<(Mended, bool)>,
    pub fn new(n: u32) -> Toll {
    pub fn of(&mut self, part: Mended, goes_on: bool) -> u64 {
    pub joined: Vec<[u32; 2]>,
    pub on_both_sides: bool,
    pub shows: Vec<u32>,
    pub tied: Vec<u32>,
    pub tied_before: u64,
    row.into_iter().fold(0, u64::saturating_add)
    row[0] = 1;
    trusted: Vec<Vec<usize>>,
    with: Vec<u32>,
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! So a large and tangled goal runs out of steps early, and `rw` goes on to read the calls as they are written, which leaves the shorter goal.
//! The price of a search for tied occurrences, in checks: as many as it would take to mend each refused part by trial, though `tied` finds the cure directly.
/// A part of the goal that the type check refused, and how it was mended. Occurrences go by their numbers.
/// The number of ways to divide `m` groups and the term into classes, with at most `steps` fewer classes than the `m + 1` things.
fn ways(m: usize, steps: usize) -> u64 {
impl Toll {
pub(super) struct Mended {
pub(super) struct Toll {
}
}
}
}
