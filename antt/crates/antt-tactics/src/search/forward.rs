











                        let entry = self.rules.has.facts[*n].of.entry;
                        let noted = seeker.shown_by(lemma, term.1)?;
                        seeker.applied_to(lemma, term, &noted)
                        self.one_look(entry, |seeker| seeker.applied_to(lemma, term, &noted))?
                    _ => self.shown_by(lemma, term.1).and_then(|noted| {
                    By::Given(k) if deep > 0 => self.looks_at(k, |seeker| {
                    continue;
                    return (yielded, Some("Steps"));
                    return (yielded, Some(if deep == depth { "Depth" } else { "Count" }));
                    }),
                    }),
                a_function = (!listed.iter().any(is_it)).then_some(it.value);
                by.fitted.set(true);
                false => self.tc.a_look(ONE_LOOK, same),
                if deep == depth || yielded == most {
                if self.tc.steps() > self.rules.give_up_at {
                left.push_back((self.given_at(at), root, deep + 1));
                let (listed, known) = (&typed[..self.listed()], self.tc.as_known(it.value));
                let at = self.rules.has.givens.len() - 1;
                let by = &self.rules.has.facts[*n];
                let is_it = |x: &(Val, Val)| self.tc.as_known(x.0) == known;
                let made = match term.0.by {
                let Some((fact, ty)) = made.filter(|it| self.is_new(it.1, &mut types[root])) else {
                return false;
                self.puts_beside(fact, ty, Some(by.of.entry));
                true => Some(*it == ty),
                yielded += 1;
                }
                }
                };
                };
            (*its, dear) = (*its || same.is_none(), dear || same.is_none());
            a_function,
            by,
            for (n, lemma) in &lemmas {
            if a_function.is_none() && self.tc.m.force(it.ty).tag() == Tag::Pi {
            if same == Some(true) {
            left_out,
            let field = Making::Field(roots[it.root].0, found.path(it));
            let field = self.keep(it.value, field);
            let same = match *its || dear {
            let same = |tc: &mut Tc| tc.one_former(*it, ty) && tc.m.conv_ty(depth, *it, ty);
            made_by,
            missed: found.missed,
            return (0, None);
            self.has.givens.push(given);
            self.puts_beside(field, it.ty, None);
            self.search.beside.push(beside);
            tried: found.fields.len(),
            }
            }
            }
            };
        (Proof { val, by }, it.ty)
        (yielded, None)
        all.map(|it| (it.proof(), it.ty)).collect()
        for (given, beside) in more {
        for (it, its) in had.iter_mut() {
        for it in &found.fields {
        givens.zip(self.search.beside.drain(place..)).collect()
        had.push((ty, dear));
        if lemmas.is_empty() {
        let (by, left_out) = (it.by, Cell::new(false));
        let (depth, mut dear) = (self.cx.depth as usize, false);
        let (val, by) = (it.val, By::Given(k));
        let all = 0..self.rules.has.facts.len();
        let all = self.hypotheses.iter().rev().filter(other);
        let beside = Beside {
        let found = fields::of(self.tc, self.cx.depth, &typed);
        let given = Given::new(it.val, ty, None);
        let givens = self.has.givens.drain(self.search.listed + place..);
        let it = &self.rules.has.givens[k];
        let lemmas = Vec::from_iter(all.filter_map(|n| Some((n, self.opened_forward(n)?))));
        let listed = &self.rules.has.givens[..self.listed()];
        let mut a_function = None;
        let mut left = VecDeque::from_iter(roots.into_iter().enumerate().map(|it| (it.1, it.0, 0)));
        let mut roots = Vec::from_iter((0..self.listed()).map(|k| self.given_at(k)));
        let mut roots = Vec::from_iter((0..self.rules.has.givens.len()).map(|k| self.given_at(k)));
        let mut types = Vec::from_iter(roots.iter().map(|it| vec![(it.1, false)]));
        let mut yielded = 0;
        let other = |it: &&Hypothesis| !listed.iter().any(|x| x.variable == Some(it.level));
        let typed = Vec::from_iter(roots.iter().map(|it| (it.0.val, it.1)));
        roots.extend(self.unlisted());
        roots.extend(self.unlisted());
        self.rules.puts_at_hand(vec![(given, beside)]);
        true
        Walked {
        while let Some((term, root, deep)) = left.pop_front() {
        }
        }
        }
        }
        }
        }
        };
    /// how many fields it has put at hand
    /// Of what comes of one term only the first fact of each type counts, so a lemma that goes round yields nothing new.
    /// Puts at hand what the listed lemmas of one premise yield: `most` facts at most, `depth` lemmas deep.
    /// Puts the fields of the listed terms and of the hypotheses at hand.
    /// Takes away the fields and made facts, from the one at `place` on.
    /// the first field that is a function and is not listed
    /// The hypotheses that the list does not name, the last bound first.
    /// Whether the type is none of these, to which it is then added. Types that are dear to tell apart are marked, count as two, and are not compared again.
    fn is_new(&mut self, ty: Val, had: &mut Vec<(Val, bool)>) -> bool {
    fn puts_beside(&mut self, it: Proof, ty: Val, made_by: Option<usize>) {
    fn unlisted(&self) -> Vec<(Proof, Val)> {
    pub a_function: Option<Val>,
    pub missed: Missed,
    pub tried: usize,
    pub(super) fn given_at(&self, k: usize) -> (Proof, Val) {
    pub(super) fn lays_out_fields(&mut self) -> Walked {
    pub(super) fn puts_at_hand(&mut self, more: Vec<(Given, Beside)>) {
    pub(super) fn runs_forward(&mut self, depth: u32, most: usize) -> Yielded {
    pub(super) fn takes_back_from(&mut self, place: usize) -> Vec<(Given, Beside)> {
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What later means put at hand: the fields of records, and facts that are made forward.
/// How many facts were made, and the `WalkStoppedAt` if the walk stopped short.
/// What the walk over the fields came to.
impl Rules {
impl Seeker<'_, '_, '_> {
pub(super) struct Walked {
pub(super) type Yielded = (usize, Option<&'static str>);
use antt_values::{Tag, Val};
use crate::added::*;
use crate::fields::{self, Missed};
use crate::rules::{Given, Rules};
use crate::tc::Tc;
use std::cell::Cell;
use std::collections::VecDeque;
use super::proof::{Beside, By, Making, Proof};
use super::seeker::{Hypothesis, ONE_LOOK, Seeker};
}
}
}
