// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What later means put at hand: the fields of records, and facts that are made forward.

use super::proof::{Beside, By, Making, Proof};
use super::seeker::{Hypothesis, ONE_LOOK, Seeker};
use crate::added::*;
use crate::fields::{self, Missed};
use crate::rules::{Given, Rules};
use crate::tc::Tc;
use antt_values::{Tag, Val};
use std::cell::Cell;
use std::collections::VecDeque;

/// What the walk over the fields came to.
pub(super) struct Walked {
    /// how many fields it has put at hand
    pub tried: usize,
    /// the first field that is a function and is not listed
    pub a_function: Option<Val>,
    pub missed: Missed,
}

/// How many facts were made, and the `WalkStoppedAt` if the walk stopped short.
pub(super) type Yielded = (usize, Option<&'static str>);

impl Rules {
    /// Takes away the fields and made facts, from the one at `place` on.
    pub(super) fn takes_back_from(&mut self, place: usize) -> Vec<(Given, Beside)> {
        let givens = self.has.givens.drain(self.search.listed + place..);
        givens.zip(self.search.beside.drain(place..)).collect()
    }

    pub(super) fn puts_at_hand(&mut self, more: Vec<(Given, Beside)>) {
        for (given, beside) in more {
            self.has.givens.push(given);
            self.search.beside.push(beside);
        }
    }
}

impl Seeker<'_, '_, '_> {
    /// Puts the fields of the listed terms and of the hypotheses at hand.
    pub(super) fn lays_out_fields(&mut self) -> Walked {
        let mut roots = Vec::from_iter((0..self.listed()).map(|k| self.given_at(k)));
        roots.extend(self.unlisted());
        let typed = Vec::from_iter(roots.iter().map(|it| (it.0.val, it.1)));
        let found = fields::of(self.tc, self.cx.depth, &typed);
        let mut a_function = None;
        for it in &found.fields {
            if a_function.is_none() && self.tc.m.force(it.ty).tag() == Tag::Pi {
                let (listed, known) = (&typed[..self.listed()], self.tc.as_known(it.value));
                let is_it = |x: &(Val, Val)| self.tc.as_known(x.0) == known;
                a_function = (!listed.iter().any(is_it)).then_some(it.value);
            }
            let field = Making::Field(roots[it.root].0, found.path(it));
            let field = self.keep(it.value, field);
            self.puts_beside(field, it.ty, None);
        }
        Walked {
            tried: found.fields.len(),
            a_function,
            missed: found.missed,
        }
    }

    pub(super) fn given_at(&self, k: usize) -> (Proof, Val) {
        let it = &self.rules.has.givens[k];
        let (val, by) = (it.val, By::Given(k));
        (Proof { val, by }, it.ty)
    }

    /// The hypotheses that the list does not name, the last bound first.
    fn unlisted(&self) -> Vec<(Proof, Val)> {
        let listed = &self.rules.has.givens[..self.listed()];
        let other = |it: &&Hypothesis| !listed.iter().any(|x| x.variable == Some(it.level));
        let all = self.hypotheses.iter().rev().filter(other);
