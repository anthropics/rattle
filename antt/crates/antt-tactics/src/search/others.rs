// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The other tactics that `search` asks, and the look for an empty type.

use super::Means;
use super::course::{Call, Ended, Found};
use super::proof::{Head, Making, Proof};
use crate::list::Function;
use crate::matcher::HeldBack;
use crate::no::{Class, Part, Res};
use crate::rules::{Fact, Taken};
use crate::tc::Tc;
use crate::{cc, grind, omega};
use antt_values::{Binder, Sort, Tm, Val, View};

/// The steps of `grind` for each of `fits`.
const FOR_A_FIT: u64 = 2_000;
/// The steps of the look for an empty type.
const FOR_AN_EMPTY_TYPE: u64 = 1_000_000;

/// What the other tactics have come to in a call.
#[derive(Default)]
pub(super) struct Asked {
    /// as `omega::closes` keeps them, for one attempt; a question that was broken off counts in the first
    pub spent: [u64; 2],
    /// how often `omega` was broken off
    broken_off: u32,
    /// one of them has left something out
    pub cut: bool,
    pub grind_ran_on: bool,
    /// `grind` has checked values at which the goal fails
    pub goal_fails: bool,
    /// its later readings, and its last course
    pub more: HeldBack,
    pub last: HeldBack,
    /// it has refused
    pub refused: bool,
}

fn pass(form: &'static str, came_to: Part) -> Part {
    Part::Form(form, vec![("came_to", came_to)])
}

fn is_a_constant(it: &Fact) -> bool {
    it.of.args.is_empty() && it.of.levels.is_empty()
}

fn term_of(tc: &mut Tc, it: &Fact) -> Tm {
    let own = Vec::from_iter(it.of.levels.iter().map(|&p| tc.m.level_param(p)));
    tc.lemma_term(&it.of.lemma, tc.cx.depth, &own)
}

impl Call<'_, '_, '_> {
    /// A proof that another tactic has written.
    fn found(&mut self, term: Tm, uses: Vec<usize>, by: &'static str) -> Found {
        let cx = self.tc.cx;
        let val = self.tc.m.later_in(cx.env, term);
        let head = (Head::Function(term, None), cx.depth);
        (self.hands(val, Making::Applied(head, Vec::new(), uses)), by)
    }

    /// The listed constants that are no listed terms.
    fn constants(&self) -> impl Iterator<Item = &Fact> {
        let is_a_term = |entry| (self.list.givens.iter()).any(|it| it.entry == Some(entry));
        (self.list.facts.iter()).filter(move |it| is_a_constant(it) && !is_a_term(it.of.entry))
    }

    /// The listed statements, for `omega`.
    fn statements(&mut self) -> Vec<(Val, Val)> {
        let mut all = Vec::from_iter(self.list.givens.iter().map(|it| (it.val, it.ty)));
        for it in Vec::from_iter(self.constants().cloned()) {
            let term = term_of(self.tc, &it);
            all.push((self.tc.m.eval_in(self.tc.cx.env, term), it.of.whole));
        }
        all
    }

    /// The listed lemmas, each once and whole.
    fn lemmas(list: &super::List, tc: &mut Tc) -> Vec<Function> {
        let mut all = Vec::from_iter(list.facts.iter().filter(|it| !is_a_constant(it)));
        all.dedup_by(|a, b| a.of.entry == b.of.entry && a.of.lemma == b.of.lemma);
        let function = |it: &Fact| Function {
            term: term_of(tc, it),
            ty: it.of.whole,
            levels: it.of.levels.to_vec(),
            in_brackets: it.of.in_brackets.to_vec(),
        };
        all.into_iter().map(function).collect()
    }

    /// Pushes its pass, if it is asked and finds no proof.
    pub fn asks_omega(&mut self, goal: Val, passes: &mut Vec<Part>) -> Res<Option<Found>> {
        if self.list.arith.is_empty() {
            return Ok(None);
        }
        let (list, listed, from) = (self.list, self.statements(), self.tc.steps());
        let steps = match self.asked.broken_off {
            0 => 2 * omega::SHARE,
            k => omega::SHARE.checked_shr(3 + k).unwrap_or(0),
        };
        let (steps, fits, spent) = (self.share(steps), self.fits.into(), &mut self.asked.spent);
        let came = self.tc.a_later_step(steps, |tc| {
            let lemmas = &mut |tc: &mut Tc| Self::lemmas(list, tc);
            let kit = (&list.arith[..], fits);
            omega::closes(tc, (tc.cx, goal), kit, &listed, lemmas, spent)
        });
        let came_to = match came.transpose()? {
            Some(omega::Closed::Proof(term)) => {
                return Ok(Some(self.found(term, Vec::new(), "Omega")));
            }
            Some(omega::Closed::NotRead) => Part::Word("GoalIsNotRead"),
            Some(omega::Closed::Refused(no)) => {
                self.asked.cut |= no.class == Class::BoundMet;
                Part::Form("Refused", vec![("refusal", Part::No(no))])
            }
            Some(omega::Closed::GaveUp(after)) => {
                self.asked.cut = true;
                Part::Form("GivenUp", vec![("after", Part::Number(after.into()))])
            }
            None => {
                self.asked.cut = true;
                self.asked.broken_off += 1;
                self.asked.spent[0] += self.tc.steps().saturating_sub(from);
                Part::Word("RanToTheCeiling")
            }
        };
        passes.push(pass("Omega", came_to));
        Ok(None)
    }

    /// For a refusal's `@more`: an equation that `omega` does not read, and that no rule among the lemmas takes.
    pub fn flag_advice(&mut self) -> Option<Val> {
        (!self.list.arith.is_empty()).then_some(())?;
        let (listed, lemmas) = (self.statements(), Self::lemmas(self.list, self.tc));
        omega::flag_advice(self.tc, self.tc.cx, &self.list.arith, &listed, lemmas)
    }

    fn may_ask_grind(&self) -> bool {
        !self.list.arith.is_empty() && self.fits > 0
    }

    /// Whether `grind` is asked at the call's own goal right after the search with the fields.
    pub fn grind_is_early(&mut self, goal: Val) -> bool {
        self.may_ask_grind()
            && !self.tc.read_by_others()
            && grind::is_plainly_a_proposition(self.tc, (self.tc.cx, goal), &self.list.arith)
    }

    /// Whether it is asked before the parts of the goal.
    pub fn grind_before_parts(&mut self, goal: Val) -> bool {
        self.may_ask_grind()
            && !(self.tc.read_by_others() || self.tc.stands.named || self.tc.stands.unfoldable)
            && grind::asks_for_no_value(self.tc, (self.tc.cx, goal), &self.list.arith)
    }

    pub fn asks_grind(&mut self, goal: Val, passes: &mut Vec<Part>) -> Res<Option<Found>> {
        if !self.may_ask_grind() {
            return Ok(None);
        }
        let entry = |it: &crate::rules::Unopened| {
            let text = (!it.back).then(|| self.list.listed[it.entry].whole);
            let brackets = it.in_brackets.clone();
            (it.lemma.clone(), brackets, it.ty, it.levels.len(), text)
        };
        let entries = Vec::from_iter(self.list.kept.iter().map(entry));
        let bounds = (
            (FOR_A_FIT * u64::from(self.fits)).min(grind::STEPS),
