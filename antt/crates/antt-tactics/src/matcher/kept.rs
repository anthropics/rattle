









                    .extend(levels.get(self.b.levels.len()..).unwrap_or_default());
                    .extend(terms.get(self.b.terms.len()..).unwrap_or_default());
                    .levels
                    .terms
                    b.terms == before && b.levels == its && it.spoiled == spoiled
                .then(|| (terms.clone(), levels.clone(), [mark.terms, mark.levels]));
                false => b.terms.starts_with(before) && b.levels.starts_with(its),
                false if self.under.is_some() => {
                flags: self.flags().map(|it| *it),
                missed: self.b.missed,
                notes,
                reports,
                return true;
                self.b
                self.b
                size_of::<Answer>() + size_of_val(&terms[..]) + size_of_val(&levels[..]),
                spoiled: mark.spoiled,
                spoiled: under.map_or(Vec::new(), |it| it.spoiled[mark.spoiled..].to_vec()),
                true => b.terms == before && b.levels == its,
                true if b.terms.starts_with(terms) && b.levels.starts_with(levels) => true,
                yes,
                }
            );
            *last = [Some(it), last[0].take()];
            .answers
            .clone();
            .find(holds)?
            .flatten()
            .for_each(|(it, had)| *it |= had);
            .get(&key)?
            .into_iter()
            .iter()
            .kept
            .zip(had)
            how.into_iter().fold(0, |all, it| all << 1 | u8::from(it)),
            if it.yes {
            let (before, its) = (&terms[..*n], &levels[..*m]);
            let (terms, levels) = (&self.b.terms, &self.b.levels);
            let it = Rc::new(Answer {
            let last = self.kept.answers.entry(key).or_default();
            let notes = (self.kept.looks > looks)
            let reports = Reports {
            let Some((terms, levels, [n, m])) = &it.notes else {
            let under = self.under.as_ref();
            match it.yes {
            p,
            return known;
            self.kept.looks += 1;
            t,
            tc.m.holds_beside(
            under.spoiled.extend(&it.reports.spoiled);
            }
            }
            });
            };
            };
        &mut self,
        (p, t): (Val, Val),
        (self.flags().into_iter().zip(it.reports.flags)).for_each(|(it, raised)| *it |= raised);
        );
        [&mut b.numeral, &mut b.unread, &mut b.shown_by_eta]
        at: At,
        if let Some((terms, levels, _)) = &it.notes {
        if let Some(known) = self.known(key) {
        if let Some(under) = self.under.as_mut().filter(|_| it.yes) {
        if tc.steps() - began > WORTH_KEEPING && untyped == self.kept.untyped {
        let (b, spoiled) = (&*self.b, self.mark().spoiled);
        let (b, wild) = (&*self.b, self.wild.is_some());
        let (began, mark, looks) = (tc.steps(), self.mark(), self.kept.looks);
        let (had, missed) = (self.flags().map(take), take(&mut self.b.missed));
        let around = self.missed_around;
        let b = &mut *self.b;
        let holds = |it: &&Rc<Answer>| {
        let how = [b.in_a_type, b.late, self.eta, wild, self.is_inside(), typed];
        let it = self
        let key = (
        let typed = self.under.is_some() && !matches!(at, At::Unknown);
        let untyped = self.kept.untyped;
        let yes = read(self, tc);
        read: impl FnOnce(&mut Self, &mut Tc) -> bool,
        self.b.missed = missed.or(self.b.missed);
        self.b.missed = self.b.missed.or(it.reports.missed);
        self.flags()
        self.looks += inner.looks;
        self.missed_around = around;
        self.missed_around |= missed.projected;
        self.untyped += inner.untyped;
        Some(it.yes)
        tc.m.meter.enters();
        tc.m.meter.leaves();
        tc: &mut Tc,
        yes
        }
        }
        }
        }
        };
    ) -> bool {
    /// An answer holds at the notes at which it was found. Later notes keep a yes whose own notes come first among them, and a no but
    /// and on whether the position may tell types.
    /// how many variables had lost their provisional notes before the reading
    /// how often the notes have been looked at, or something was let through unread
    /// how often two λs have been entered at no type: at another position they may have one, so what rests on that is not kept
    /// in a second reading, where a variable that has a note, or has lost it, fits more.
    /// the last two for each pair: a pair is mostly met by turns before and after the notes of its neighbors
    /// The notes after the reading, and how many stood before it. None: it did not look at them.
    /// What `read` answers for the pair, or has answered. In a second reading the answer also turns on whether binders are around,
    /// What a reading that goes on with these notes has met counts here too. (One that only tests a line or cases does not count.)
    answers: Map<(Val, Val, u8), [Option<Rc<Answer>>; 2]>,
    flags: [bool; 3],
    fn flags(&mut self) -> [&mut bool; 3] {
    fn known(&mut self, key: (Val, Val, u8)) -> Option<bool> {
    missed: Misses,
    notes: Option<(Vec<(Key, Val)>, Vec<(u32, Level)>, [usize; 2])>,
    pub fn counts_too(&mut self, inner: &Answers) {
    pub fn once(
    pub looks: u64,
    pub untyped: u64,
    reports: Reports,
    spoiled: usize,
    spoiled: Vec<Key>,
    yes: bool,
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Answers for pairs that were dear. Nested calls name their arguments again in their bodies, so one pair is met many times.
/// A pair that took more steps than this is not read twice.
/// The reports that are taken back somewhere, so that they have to be raised again.
/// What one reading keeps.
const WORTH_KEEPING: u64 = 16;
impl Answers {
impl Fit<'_> {
pub(super) struct Answers {
struct Answer {
struct Reports {
use antt_values::{Level, Map, Val};
use crate::tc::Tc;
use std::mem::take;
use std::rc::Rc;
use super::bundles::Misses;
use super::fit::{At, Fit};
use super::Key;
}
}
}
}
}
