// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Text of a call that goes into no term: it is read to its end and put to the kernel.

use crate::call::Infers;
use crate::task::{Arg, Met, Reading};
use crate::wait::{Ending, Ends, Mark, On, Origin, Role};
use crate::{Cx, El, Out, Res};
use antt_tree::call::Reads;
use antt_tree::finding::BlankOrigin;
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::{BlankId, Name, Tm, Val};
use std::mem::take;

/// Texts, each with its term and type.
type Typed = Vec<(TmId, [Tm; 2])>;

impl El<'_, '_> {
    /// A placeholder for the text, which nothing will fill.
    pub fn for_no_term(&mut self, cx: Cx, e: TmId, ty: Val) -> Out {
        let (what, role) = (BlankOrigin::StandIn, Role::StandIn);
        let (b, out) = self.blank(cx, ty, self.tree.at(e), what, role);
        self.tasks.in_vain.insert(b, false);
        out
    }

    /// Whether the terms name what stands for a term that will not come.
    pub fn holds_a_call_with_no_term(&mut self, terms: &[Tm]) -> bool {
        let mut open = Vec::new();
        if !self.tasks.in_vain.is_empty() {
            terms.iter().for_each(|&t| self.all_open(t, &mut open));
        }
        let never = |b| self.tasks.in_vain.contains_key(&b) && self.role(b) == Role::StandIn;
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if never(b)))
    }

    /// A part of the term still waits to be built or let through.
    pub fn lacks_a_term(&mut self, t: Tm) -> bool {
        let mut open = Vec::new();
        self.all_open(t, &mut open);
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if self.will_be_filled(b)))
    }

    /// A check in the text, or a part of its terms, is undecided, though it needs no term that is missing.
    pub fn waits_for_no_call(&mut self, text: TmId, terms: &[Tm]) -> bool {
        let mut open = Vec::new();
        terms.iter().for_each(|&t| self.all_open(t, &mut open));
        let may_come = |on| !self.hangs_on_no_term(on) && !self.waits_in_vain(on, None, None);
        let waits = |b| {
            self.role(b) == Role::StandIn && (self.waits_for(b).into_iter().flatten()).any(may_come)
        };
        let mut all = self.still_waiting(Mark::default()).into_iter();
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if waits(b)))
            || all.any(|(.., on, (_, its))| {
                its.is_some_and(|t| self.holds_text(text, t) && !self.holds_a_refused_call(t))
                    && !on.into_iter().any(|on| self.hangs_on_no_term(on))
            })
    }

    fn holds_a_refused_call(&self, text: TmId) -> bool {
        (self.tasks.passed.iter()).any(|it| self.holds_text(text, it.met.e))
    }

    /// The placeholder for an inner call, under all its text, which is still checked. `refused`: its no was passed, or it lacks a term; else its
    /// goal never came.
    pub(in crate::task) fn not_made(&mut self, met: &Met, ty: Val, refused: bool) -> Res<Out> {
        // (the last no that was passed is its own)
        let ran = (self.tasks.passed.last()).is_some_and(|it| it.met.e == met.e);
        let tactic = met.tactic(self);
        let by_types = tactic.by_hypotheses && tactic.reads == Reads::Applied;
        let lacks_its_goal = refused && self.goal_is_open(met);
        let since = self.mark();
        self.readings_end(met, lacks_its_goal && by_types)?;
        if let Some(begun) = self.has_ended(met.cx).filter(|_| lacks_its_goal) {
            let mut open = Vec::new();
            self.open_as_read(met.cx, ty, &mut open);
            for on in open {
                if let (On::Blank(b), false) = (on, self.is_older(begun, on)) {
                    self.tasks.in_vain.entry(b).or_insert(true);
                }
            }
        }
        let settled = ran && self.are_functions_of_their_blanks(met);
        if let Some(k) = self.lists_around(met.cx) {
            self.tasks.lists[k].unsettled |= !settled;
        }
        let mut all = self.over_their_own(met, since)?;
        all.extend(self.read_what_is_left(met)?);
        let all = all.into_iter().map(|it| it.1);
        let all = Vec::from_iter(all.filter(|it| self.m.terms.var(it[0]).is_none()));
        let tm = self.for_no_term(met.cx, met.e, ty).tm;
        let tm = self.under_lets(met.cx, Name(0), &all, false, tm);
        Ok(Out::term(tm))
    }

    pub(super) fn are_functions_of_their_blanks(&mut self, met: &Met) -> bool {
        (met.entries()).all(|it| self.hinders_binding(met, it, true).is_none())
    }

    /// The last terms, and the entries of a tactic that reads on demand.
    fn read_what_is_left(&mut self, met: &Met) -> Res<Typed> {
        let mut read = Vec::new();
        for text in self.read_on_demand(met) {
            if let Text::Call(_) | Text::Blank = self.tree[text] {
                let inside = self.inside_a_call(met.cx);
                let ty = self.type_of_a_call(inside, text, met.call);
