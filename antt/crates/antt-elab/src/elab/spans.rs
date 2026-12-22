














                        (at + 1) % 60
                        next(60)
                    at = if next(4) == 0 {
                    first.1 = later.1;
                    list.entry(ids[at]).or_insert(Span::at(k + at * 100));
                    map.entry(ids[at]).or_insert(Span::at(k + at * 100));
                    } else {
                    };
                (list, map)
                for k in 0..next(30) {
                if same {
                let (mut list, mut map, mut at) = (Spans::default(), Map::new(), next(20));
                let same = later.0 == first.0;
                same
                }
                }
            (seed >> 8) % below
            *had = span;
            assert!(ids.iter().all(|t| list.get(t) == map.get(t)));
            assert!(ids.iter().all(|t| list.get(t) == map.get(t)));
            Err(_) => self.others.entry(t).or_insert(span),
            Err(_) => self.others.get(t),
            kept
            kept.dedup_by(|later, first| {
            kept.extend(self.others.into_sorted());
            kept.sort_by_key(|it| it.0);
            kept.sort_by_key(|it| it.0);
            let ((mut list, mut map), other) = (made(), made());
            let (list, map) = (list.rekeyed(turn), map.rekeyed(turn));
            let mut made = || {
            let to = Vec::from_iter((0..60).map(|_| ids.get(next(90)).copied()));
            let turn = |t: TmId| to[(t.index() - ids[0].index()) as usize];
            list.absorb(other.0);
            map.absorb(other.1);
            Ok(at) => &mut self.rising[at].1,
            Ok(at) => Some(&self.rising[at].1),
            others: Map::default(),
            others: Map::default(),
            return self.rising.push((t, span));
            rising: LazyCell::new(Box::new(sorted)),
            rising: LazyCell::new(Box::new(Vec::new)),
            seed = (seed * 1103515245 + 12345) % (1 << 31);
            });
            };
        (entries.into_iter()).for_each(|(t, span)| self.put(t, span, true));
        crate::hash::fit(&mut kept);
        Entry(self, t)
        for _ in 0..300 {
        if !self.others.is_empty() {
        if anew {
        if self.rising.last().is_none_or(|last| last.0 < t) {
        kept.retain_mut(|it| turn(it.0).map(|new| it.0 = new).is_some());
        let had = match self.rising.binary_search_by_key(&t, |it| it.0) {
        let ids = Vec::from_iter((0..60).map(|_| ts.add(antt_terms::syntax::Tm::IType)));
        let mut kept = std::mem::take(&mut *self.rising);
        let mut next = |below: usize| {
        let mut seed = 1usize;
        let sorted = || {
        let ts = antt_terms::syntax::Terms::new();
        match self.rising.binary_search_by_key(t, |it| it.0) {
        self.0.put(self.1, span, false);
        self.extend(other.rising.drain(..).chain(other.others.into_sorted()));
        self.rising.reserve(other.rising.len());
        Spans {
        Spans {
        }
        }
        }
        }
        }
        }
        }
        };
        };
        };
    #[cfg(test)]
    #[test]
    /// `anew`: whether `span` replaces a place that `t` has.
    /// After [`Spans::rekeyed`] the sort waits for the first use, since most lists are read only for a refusal.
    /// As [`Map::absorb`].
    /// As [`Map::rekeyed`].
    /// Sorted. Nearly every term is noted as it is made, with a greater handle than any before it, and so is pushed here unhashed.
    /// the rest, each below the last of `rising`
    fn default() -> Spans {
    fn extend<I: IntoIterator<Item = (TmId, Span)>>(&mut self, entries: I) {
    fn it_answers_as_a_map_does() {
    fn put(&mut self, t: TmId, span: Span, anew: bool) {
    others: Map<TmId, Span>,
    pub fn absorb(&mut self, mut other: Spans) {
    pub fn entry(&mut self, t: TmId) -> Entry<'_> {
    pub fn get(&self, t: &TmId) -> Option<&Span> {
    pub fn or_insert(self, span: Span) {
    pub fn rekeyed(mut self, turn: impl Fn(TmId) -> Option<TmId>) -> Spans {
    rising: LazyCell<List, Box<dyn FnOnce() -> List + Send>>,
    use super::*;
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Where in the text each built term came from.
/// A map from terms to places.
impl Default for Spans {
impl Entry<'_> {
impl Extend<(TmId, Span)> for Spans {
impl Spans {
mod tests {
pub struct Entry<'s>(&'s mut Spans, TmId);
pub struct Spans {
type List = Vec<(TmId, Span)>;
use antt_terms::syntax::TmId;
use crate::hash::Map;
use crate::span::Span;
use std::cell::LazyCell;
}
}
}
}
}
}
