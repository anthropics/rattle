// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where in the text each built term came from.

use crate::hash::Map;
use crate::span::Span;
use antt_terms::syntax::TmId;
use std::cell::LazyCell;

/// A map from terms to places.
pub struct Spans {
    /// Sorted. Nearly every term is noted as it is made, with a greater handle than any before it, and so is pushed here unhashed.
    /// After [`Spans::rekeyed`] the sort waits for the first use, since most lists are read only for a refusal.
    rising: LazyCell<List, Box<dyn FnOnce() -> List + Send>>,
    /// the rest, each below the last of `rising`
    others: Map<TmId, Span>,
}

type List = Vec<(TmId, Span)>;

impl Default for Spans {
    fn default() -> Spans {
        Spans {
            rising: LazyCell::new(Box::new(Vec::new)),
            others: Map::default(),
        }
    }
}

pub struct Entry<'s>(&'s mut Spans, TmId);

impl Entry<'_> {
    pub fn or_insert(self, span: Span) {
        self.0.put(self.1, span, false);
    }
}

impl Spans {
    pub fn entry(&mut self, t: TmId) -> Entry<'_> {
        Entry(self, t)
    }

    pub fn get(&self, t: &TmId) -> Option<&Span> {
        match self.rising.binary_search_by_key(t, |it| it.0) {
            Ok(at) => Some(&self.rising[at].1),
            Err(_) => self.others.get(t),
        }
    }

    /// `anew`: whether `span` replaces a place that `t` has.
    fn put(&mut self, t: TmId, span: Span, anew: bool) {
        if self.rising.last().is_none_or(|last| last.0 < t) {
            return self.rising.push((t, span));
        }
        let had = match self.rising.binary_search_by_key(&t, |it| it.0) {
            Ok(at) => &mut self.rising[at].1,
            Err(_) => self.others.entry(t).or_insert(span),
        };
        if anew {
            *had = span;
        }
    }

    /// As [`Map::absorb`].
    #[cfg(test)]
    pub fn absorb(&mut self, mut other: Spans) {
        self.rising.reserve(other.rising.len());
        self.extend(other.rising.drain(..).chain(other.others.into_sorted()));
    }

