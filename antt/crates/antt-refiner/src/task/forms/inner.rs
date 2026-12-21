// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The no of a call inside a row's lists: when the row goes past it, and on what terms.

use super::{Lists, Passed};
use crate::call::Infers;
use crate::task::{Arg, Heard, Listed, Met, is_a_statement_at_sight, is_plainly_data};
use crate::text::Rule;
use crate::wait::{Because, Mark, On, Role, Trial};
use crate::{Cx, El, Res};
use antt_tree::Finding;
use antt_tree::call::{Form, No, Reads, Takes};
use antt_tree::finding::Matter;
use antt_tree::made::{NoteKind, OfACall};
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::{BlankId, Tm, Val};
use std::rc::Rc;

/// How much had been made, the lists, and the trial in which the text is read.
type Asking = (Mark, usize, Trial);

impl El<'_, '_> {
    /// The no of a call, or of a row that has ended, which stands at `cx`. `Ok`: that is in lists, and their row goes past it.
    pub(in crate::task) fn past_or_refused(&mut self, cx: Cx, met: &Rc<Met>, heard: Heard) -> Res {
        let Some(k) = self.lists_around(cx) else {
            // (a term that was tried and kept is not undone for a late no)
            let kept = (self.standing(cx).in_a_try as usize).checked_sub(1);
            return Err(match kept.is_some_and(|it| self.tasks.kept[it]) {
                true => self.for_good(met, heard),
                false => self.refused(met, heard),
            });
        };
        if heard.rank == No::STANDS {
            return Err(self.for_good(met, heard));
        }
        let (lists, no) = (
            &self.tasks.lists[k],
            &self.tasks.nos[heard.answer as usize].0,
        );
        let entry = self.entry_of_lists(cx, k);
        // (a text for which the outer call has asked is none of these)
        let at = (lists.entries.partition_point(|it| it.1 < entry)).checked_sub(1);
        let all = (lists.call, 0, lists.begun.mark.blanks);
        let (text, _, from) = at.map_or(all, |at| lists.entries[at]);
        let beside = if lists.dropped { text } else { lists.call };
        let lifted = self.has_lifted_a_form(lists.begun.forms, beside);
        let in_vain = self.standing(cx).proves && no.looked && !heard.broke_off;
        let it = Passed {
            lists: k,
            entry,
            met: met.clone(),
            lifted,
            whole: lifted || in_vain,
            in_a_proof: self.is_final(heard.answer),
            heard,
        };
        if self.might_turn(&it, text)
            || self.would_hide_text(&it, beside)
            || self.is_a_ceiling_that_stops(&it)
            || self.decide_outside(k)
        {
            return Err(self.for_good(met, it.heard));
        }
        // (an instance that is not found yet may hang on the missing term)
        for b in (from..self.mark().blanks).map(BlankId) {
            let here = |cx| self.entry_of_lists(cx, k) == entry;
            if self.role(b) == Role::Instance && self.is_open(b) && here(self.origin(b).cx) {
                self.drop_filling(b);
            }
        }
        self.tasks.passed.push(it);
        Ok(())
    }

    /// A running task is about to have a text read that stands in these lists. Their first no undoes that reading.
    pub(in crate::task) fn asks_in_lists(&mut self, k: usize) -> Option<Asking> {
        (self.first_no(k).is_none()).then(|| (self.mark(), k, self.begin_trial_in_place()))
    }

    /// None: the reading is undone.
    pub(in crate::task) fn was_asked_in_lists(
        &mut self,
        (from, k, trial): Asking,
        (met, text): (&Met, TmId),
        found: Res<Tm>,
    ) -> Res<Option<Tm>> {
        let stopped = (found.as_ref()).is_err_and(|no| !crate::drive::blames_the_text(no));
        let Some(first) = self.first_no(k).filter(|_| !stopped).cloned() else {
            return self.keep_with(trial, found).map(Some);
        };
        // (it cannot be read again with no type, so this reading has to be whole)
        let blind = self.infers(text) == Infers::No;
        let whole = |_| self.is_whole_but_for_a_call(&first, from, text);
        if blind && let Err(no) = found.and_then(whole) {
            return self.keep_with(trial, Err(no));
        }
        self.drop_trial(trial).does_not_count(Because::AskedAgain);
        (self.tasks.lists[k].asked).extend((blind && met.lists != 0).then_some(text));
        // (the text is read again on the terms of that reading)
        (self.tasks.passed).push(Passed {
            whole: false,
            ..first
        });
        Ok(None)
    }

    fn is_whole_but_for_a_call(&mut self, first: &Passed, from: Mark, text: TmId) -> Res {
        let blanks = (from.blanks..self.mark().blanks).map(BlankId);
        let terms = blanks.filter(|&b| self.is_open(b) && self.will_be_filled(b));
        let terms = terms.filter_map(|b| self.waits_for(b));
        let checks = self.still_waiting(from).into_iter().map(|it| it.3);
        let may_come = |all: &Vec<On>| !all.iter().any(|&on| self.hangs_on_no_term(on));
        if let Some(on) = checks.chain(terms).filter(may_come).flatten().next() {
            return Err(self.is_not_determined(text, on));
        }
        self.levels_hold(from)?;
        match self.nothing_waits_since(from) {
            true => Ok(()),
            false => Err(self.for_good(&first.met, first.heard.clone())),
        }
    }

    /// The no may become a yes when something is written out.
    fn might_turn(&mut self, it: &Passed, entry: TmId) -> bool {
        let (lists, no) = (
            &self.tasks.lists[it.lists],
            &self.tasks.nos[it.heard.answer as usize].0,
        );
        // (what went with lists that a row inside has dropped cannot be written out here)
        let gone = matches!(it.heard.open, Some(On::Blank(b)) if self.role(b) == Role::Dropped);
        let outside = |on| !lists.tried || self.is_older(lists.begun.mark, on);
        !gone && (it.heard.open.is_some_and(outside) || !lists.tried && no.is_for_now())
            || it.in_a_proof && !self.is_passed_in_a_proof(it, entry)
    }

    /// The terms of s4 R4.13.8 that can be judged before the lists end.
    fn is_passed_in_a_proof(&mut self, it: &Passed, entry: TmId) -> bool {
        let lists = &self.tasks.lists[it.lists];
        let (call, cx, begun) = (lists.call, lists.cx, lists.begun);
        let apart = |pair: &[TmId]| match self.tree[pair[0]] {
            Text::Call(call) => {
                let shape = self.tree[call].shape as usize;
                let takes = self.tactic_of(call).map(|it| &it.shapes[shape].takes);
                let mut args = self.tree[self.tree[call].args]
                    .iter()
                    .zip(takes.into_iter().flatten());
                args.any(|it| it == (&pair[1], &Takes::List))
            }
            Text::Elim { cases, .. } => self.tree[cases].iter().any(|it| it.body == pair[1]),
            _ => false,
        };
        let open = self.tasks.for_a_goal.get(&it.heard.answer);
        let own = open.is_some_and(|all| all.iter().all(|&on| !self.is_older(begun.mark, on)));
        let is_read = self.stands(cx).in_a_type || !self.is_in_a_shut_body(cx);
        let is_apart =
            self.standing(cx).tried || self.in_an_entry(cx) || self.ambient(cx).in_a_form;
        let sees_more = it.met.tactic(self).sees_all || lists.tactic(self).reads == Reads::OnDemand;
        let heavy = self.find_text(call, |t| self.is_a_form_or_a_row(t));
        let way = self.way_down(entry, it.met.e);
        own && !(way.windows(2).any(apart) || self.standing(it.met.cx).proves)
            && !(is_read || is_apart || sees_more || heavy.is_some())
            && (lists.goal).is_some_and(|goal| self.no_value_turns_on(cx, goal))
    }

    fn is_a_form_or_a_row(&self, t: TmId) -> bool {
        match self.tree[t] {
            Text::Call(call) => (self.tactic_of(call))
                .is_some_and(|it| matches!(it.form, Form::FirstOf | Form::OrElse)),
            it => matches!(it, Text::Unfold(..)),
        }
    }

    /// To go on would pass a hole in `beside`, or what is not admitted, or leave text unread where all has to be read.
    fn would_hide_text(&self, it: &Passed, beside: TmId) -> bool {
        let lists = &self.tasks.lists[it.lists];
        let mut unread = self.tasks.not_read.iter().skip(lists.begun.not_read);
        self.has_a_hole(beside)
            || self.lists_what_is_not_admitted(&it.met).is_some()
            || it.whole && unread.any(|&t| self.holds_text(lists.call, t))
    }

    /// With more steps the inner call might serve, and the outer call could not have served as it is written.
    fn is_a_ceiling_that_stops(&self, it: &Passed) -> bool {
        let lists = &self.tasks.lists[it.lists];
        // (there the row itself may be gone past)
        let passes = lists.nested || self.standing(lists.cx).tried;
        if !it.heard.broke_off || passes || self.tasks.ceilings_passed.contains(&it.heard.answer) {
            return false;
        }
        let rewrites = lists.tactic(self).matches && lists.tactic(self).asks_for_its_goal;
        let undecided = |from| !rewrites && self.a_call_waits_between(lists.begun.mark, from);
        let mut passed = self.nos_passed_in(it.lists).peekable();
        lists.dropped
            || passed.peek().is_some() && passed.all(|other| other.entry != it.entry)
            || lists.reading.is_some_and(undecided)
    }

    pub(super) fn nos_passed_in(&self, k: usize) -> impl Iterator<Item = &Passed> {
        let all = self.tasks.passed.iter();
        (all.skip(self.tasks.lists[k].begun.passed)).filter(move |it| it.lists == k)
    }

    pub(super) fn first_no(&self, k: usize) -> Option<&Passed> {
        self.nos_passed_in(k).next()
    }

    /// The lists, or their call's work, have solved what was open before them.
    pub(super) fn have_decided_outside(&self, k: usize) -> bool {
        (self.tasks.lists[k].watched).is_some_and(|it| self.has_moved_outside(it))
    }
