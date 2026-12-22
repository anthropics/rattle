


































                    .iter()
                    .zip(takes.into_iter().flatten());
                    return true;
                && self.holds_text(self.tasks.lists[it.lists].call, text)
                .is_some_and(|it| matches!(it.form, Form::FirstOf | Form::OrElse)),
                args.any(|it| it == (&pair[1], &Takes::List))
                false => self.refused(met, heard),
                if self.tasks.in_vain.get(&b) == Some(&false) {
                let mut args = self.tree[self.tree[call].args]
                let shape = self.tree[call].shape as usize;
                let takes = self.tactic_of(call).map(|it| &it.shapes[shape].takes);
                self.drop_filling(b);
                self.find_text(self.tasks.lists[it.lists].call, |t| t == e || t == it.met.e);
                true => self.for_good(met, heard),
                work.extend(self.waits_for(b).unwrap_or_default());
                }
            && !(is_read || is_apart || sees_more || heavy.is_some())
            && !blanks.any(|b| self.is_open(b) && own(b))
            && !is(|t| matches!(t, Text::Unfold(..)))
            && !matches!(self.call_waits_for(met), Some(On::Blank(b)) if self.m.is_frozen(b))
            && !self.nos_passed_in(k).any(last_term)
            && !text.is_some_and(|t| self.has_a_hole(t))
            && (lists.goal).is_some_and(|goal| self.no_value_turns_on(cx, goal))
            && self.jobs_given_up() == lists.begun.given_up
            && self.tasks.not_read.len() == lists.begun.not_read
            &self.tasks.lists[it.lists],
            &self.tasks.lists[k],
            &self.tasks.nos[heard.answer as usize].0,
            &self.tasks.nos[it.heard.answer as usize].0,
            (it.whole || compared && (!self.sketch || for_now()))
            ..first
            // (a term that was tried and kept is not undone for a late no)
            _ => false,
            closed && met.goal.is_some_and(proves) && self.variables_wait_for(met).is_none();
            ended.is_some_and(|it| !self.is_older(it, on)) && !is(|t| matches!(t, Text::Call(_)))
            entry,
            Err(no) => Err(self.refusal_of(trial, Some(no.clone()), no)),
            false => Err(self.for_good(&first.met, first.heard.clone())),
            false => self.with_standing(cx, |it| it.proves = true),
            first == Some(it.met.e) || self.holds_text(e, it.met.e)
            found = Err(self.for_good(&first.met, first.heard));
            heard,
            if let (On::Blank(b), true) = (on, seen.insert(on)) {
            if self.role(b) == Role::Instance && self.is_open(b) && here(self.origin(b).cx) {
            in_a_proof: self.is_final(heard.answer),
            it => matches!(it, Text::Unfold(..)),
            let ended = unread.and_then(|cx| self.has_ended(cx));
            let entry = self.entry_of_lists(cx, k);
            let first =
            let first = self.first_no(k).expect("it was passed").clone();
            let for_now = || self.tasks.nos[it.heard.answer as usize].0.is_for_now();
            let here = |cx| self.entry_of_lists(cx, k) == entry;
            let kept = (self.standing(cx).in_a_try as usize).checked_sub(1);
            lifted,
            lists: k,
            met: met.clone(),
            Ok(it) => self.keep_trial(trial).map(|()| it),
            return cx;
            return Err(match kept.is_some_and(|it| self.tasks.kept[it]) {
            return Err(self.for_good(&it.met, it.heard));
            return Err(self.for_good(met, heard));
            return Err(self.for_good(met, it.heard));
            return Err(self.is_not_determined(text, on));
            return false;
            return false;
            return false;
            return found;
            return self.keep_with(trial, Err(no));
            return self.keep_with(trial, found).map(Some);
            self.nos_passed_in(k).filter(move |it| it.entry == entry)
            self.standing(cx).tried || self.in_an_entry(cx) || self.ambient(cx).in_a_form;
            Text::Call(call) => (self.tactic_of(call))
            Text::Call(call) => {
            Text::Elim { cases, .. } => self.tree[cases].iter().any(|it| it.body == pair[1]),
            true => cx,
            true => Ok(()),
            watched, reading, ..
            whole: false,
            whole: lifted || in_vain,
            || it.in_a_proof && !self.is_passed_in_a_proof(it, entry)
            || it.whole && unread.any(|&t| self.holds_text(lists.call, t))
            || lists.reading.is_some_and(undecided)
            || passed.peek().is_some() && passed.all(|other| other.entry != it.entry)
            || reading.is_some_and(|from| self.need_outside(k, from))
            || self.decide_outside(k)
            || self.is_a_ceiling_that_stops(&it)
            || self.lists_what_is_not_admitted(&it.met).is_some()
            || self.would_hide_text(&it, beside)
            }
            }
            }
            });
        !gone && (it.heard.open.is_some_and(outside) || !lists.tried && no.is_for_now())
        !lists.unsettled
        &mut self,
        &mut self,
        (all.skip(self.tasks.lists[k].begun.passed)).filter(move |it| it.lists == k)
        (from, k, trial): Asking,
        (met, text): (&Met, TmId),
        (never || ended())
        (self.first_no(k).is_none()).then(|| (self.mark(), k, self.begin_trial_in_place()))
        (self.goal_is_open(met) || self.holds_a_call_with_no_term(&terms))
        (self.lists_around(cx)).is_some_and(|k| self.tasks.lists[k].dropped)
        (self.tasks.lists[k].asked).extend((blind && met.lists != 0).then_some(text));
        (self.tasks.lists[k].watched).is_some_and(|it| self.has_moved_outside(it))
        (self.tasks.passed).push(Passed {
        );
        );
        // (a form has a rule of its own, and a hole is shown)
        // (a text for which the outer call has asked is none of these)
        // (an instance that is not found yet may hang on the missing term)
        // (by the tree, since a host gives its texts any places)
        // (it cannot be read again with no type, so this reading has to be whole)
        // (the text is read again on the terms of that reading)
        // (there the row itself may be gone past)
        // (what went with lists that a row inside has dropped cannot be written out here)
        all.take_while(|&at| at > before).last().unwrap_or(0)
        false
        Finding::new(no.at, Matter::ByATactic { kind, answer })
        for b in (from..self.mark().blanks).map(BlankId) {
        found: Res<Tm>,
        if !it.heard.broke_off || passes || self.tasks.ceilings_passed.contains(&it.heard.answer) {
        if !self.in_a_row(cx) || self.standing(cx).proves || is_plainly_data(self.m, cx.k, ty) {
        if blind && let Err(no) = found.and_then(whole) {
        if heard.rank == No::STANDS {
        if let Some(it) = self.tasks.passed.iter().find(stands).cloned() {
        if let Some(on) = checks.chain(terms).filter(may_come).flatten().next() {
        if self.has_ended(met.cx).is_none() {
        if self.might_turn(&it, text)
        if tried && found.is_ok() && self.need_outside(k, from) {
        let (answer, no) = (it.heard.answer, &self.tasks.nos[it.heard.answer as usize].0);
        let (call, cx, begun) = (lists.call, lists.cx, lists.begun);
        let (from, others) = (self.mark(), self.tasks.entries.len() as u32);
        let (k, passed) = (met.place(), self.tasks.passed.len());
        let (lists, no) = (
        let (lists, no) = (
        let (mut work, mut seen) = (vec![on], antt_values::Set::default());
        let (text, _, from) = at.map_or(all, |at| lists.entries[at]);
        let all = (lists.call, 0, lists.begun.mark.blanks);
        let all = self.tasks.passed.iter();
        let all = std::iter::successors(Some(self.standing(cx).entry), up);
        let apart = |pair: &[TmId]| match self.tree[pair[0]] {
        let at = (lists.entries.partition_point(|it| it.1 < entry)).checked_sub(1);
        let before = self.tasks.lists[k].begun.entries;
        let begun = self.tasks.lists[k].begun.mark;
        let beside = if lists.dropped { text } else { lists.call };
        let blanks = (from.blanks..self.mark().blanks).map(BlankId);
        let blind = self.infers(text) == Infers::No;
        let call = |t| matches!(self.tree[t], Text::Call(_));
        let checks = self.still_waiting(from).into_iter().map(|it| it.3);
        let ended = || {
        let entry = self.entry_of_lists(cx, k);
        let gone = matches!(it.heard.open, Some(On::Blank(b)) if self.role(b) == Role::Dropped);
        let heavy = self.find_text(call, |t| self.is_a_form_or_a_row(t));
        let holds = |it: &&Passed| self.holds_text(self.tasks.lists[it.lists].call, text);
        let in_vain = self.standing(cx).proves && no.looked && !heard.broke_off;
        let is = |such: fn(Text) -> bool| text.is_some_and(|t| such(self.tree[t]));
        let is_apart =
        let is_read = self.stands(cx).in_a_type || !self.is_in_a_shut_body(cx);
        let it = Passed {
        let it = self.passed_around(cx).next()?;
        let kind = no.kind();
        let kind = NoteKind::Call(OfACall::NotRead);
        let last_term = |it: &Passed| it.met.args.iter().any(|it| matches!(it, Arg::Rest));
        let level = |on: &On| matches!(on, On::Level(_));
        let lifted = self.has_lifted_a_form(lists.begun.forms, beside);
        let lists = &mut self.tasks.lists[k];
        let lists = &self.tasks.lists[it.lists];
        let lists = &self.tasks.lists[it.lists];
        let lists = &self.tasks.lists[it.lists];
        let lists = &self.tasks.lists[k];
        let Lists {
        let may_come = |all: &Vec<On>| !all.iter().any(|&on| self.hangs_on_no_term(on));
        let may_end = !met.outer.is_empty() && self.find_text(text, call).is_some();
        let mut all = self.still_waiting(from).into_iter();
        let mut blanks = (lists.begun.mark.blanks..self.mark().blanks).map(BlankId);
        let mut found = read(self);
        let mut passed = self.nos_passed_in(it.lists).peekable();
        let mut unread = self.tasks.not_read.iter().skip(lists.begun.not_read);
        let never = matches!(on, On::Blank(b) if self.tasks.in_vain.contains_key(&b));
        let on = self.call_waits_for(met);
        let open = self.tasks.for_a_goal.get(&it.heard.answer);
        let outside = |&on: &On| self.is_older(begun, on);
        let outside = |on| !lists.tried || self.is_older(lists.begun.mark, on);
        let own = open.is_some_and(|all| all.iter().all(|&on| !self.is_older(begun.mark, on)));
        let own = |b| self.lists_around(self.origin(b).cx) == Some(k);
        let passes = lists.nested || self.standing(lists.cx).tried;
        let proves = |it: crate::Goal| is_a_statement_at_sight(self.m, met.cx.k, it.ty);
        let refused = self.tasks.passed[passed..].iter().any(|it| it.lists == k);
        let rewrites = lists.tactic(self).matches && lists.tactic(self).asks_for_its_goal;
        let sees_more = it.met.tactic(self).sees_all || lists.tactic(self).reads == Reads::OnDemand;
        let settled =
        let since = (self.lists_around(cx)).map_or([0; 2], |k| self.tasks.lists[k].begun.read);
        let Some(first) = self.first_no(k).filter(|_| !stopped).cloned() else {
        let Some(k) = self.lists_around(cx) else {
        let Some(k) = self.lists_around(met.cx) else {
        let Some(trial) = trial else {
        let stands = |it: &&Passed| {
        let stopped = (found.as_ref()).is_err_and(|no| !crate::drive::blames_the_text(no));
        let terms = blanks.filter(|&b| self.is_open(b) && self.will_be_filled(b));
        let terms = terms.filter_map(|b| self.waits_for(b));
        let terms = Vec::from_iter(met.args.iter().flat_map(Arg::readings).map(|it| it.tm));
        let trial = may_end.then(|| self.begin_trial());
        let tried = refused && !self.tasks.lists[k].dropped;
        let undecided = |from| !rewrites && self.a_call_waits_between(lists.begun.mark, from);
        let up = |&at: &u32| Some(self.tasks.entries[(at as usize).checked_sub(1)?].0);
        let way = self.way_down(entry, it.met.e);
        let whole = |_| self.is_whole_but_for_a_call(&first, from, text);
        lists.dropped
        lists.entries.push((text, others, from.blanks));
        lists.reading = Some(from);
        match found {
        match self.nothing_waits_since(from) {
        match self.sketch && !self.open_now().iter().all(level) {
        match self.tree[t] {
        met.lists != 0 && self.first_no(met.place()).is_some()
        met: &Met,
        Ok(())
        Ok(())
        Ok(None)
        on.is_some_and(|on| self.tasks.lists[k].shown.contains(&on))
        own && !(way.windows(2).any(apart) || self.standing(it.met.cx).proves)
        read: impl FnOnce(&mut Self) -> Res<Listed>,
        self.drop_trial(trial).does_not_count(Because::AskedAgain);
        self.has_a_hole(beside)
        self.levels_hold(from)?;
        self.lists_around(cx).into_iter().flat_map(move |k| {
        self.nos_passed_in(k).next()
        self.note(self.tree.at(text), kind, Vec::new());
        self.note_as_not_read(text);
        self.pass_over_all(text, since, Rule::NeedsACall);
        self.passed_around(cx).any(|it| {
        self.tasks.lists[k].reading = None;
        self.tasks.lists[k].unsettled |= !settled;
        self.tasks.lists[k].watched.is_some() && all.any(|it| it.3.iter().any(outside))
        self.tasks.not_read.push(text);
        self.tasks.passed.push(it);
        Some(self.as_it_was_said(self.tasks.passed.iter().find(holds)?))
        Some(self.tasks.lists[it.lists].begun.mark)
        text: TmId,
        watched.is_some_and(|it| self.moves_outside(it))
        while let Some(on) = work.pop() {
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self.tasks.lists[k];
        })
        })
        });
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Res<Listed> {
    ) -> Res<Option<Tm>> {
    /// `read` reads an entry of a row's call. It decides nothing outside before it is known whether a call in it is refused.
    /// A comparison since the mark waits for what was open before the lists.
    /// A no was passed in its own lists, so it can give no term.
    /// A no was passed in the call's entry, and it lacks its goal or the missing term. But what it still lacks from outside lists that have
    /// A running task is about to have a text read that stands in these lists. Their first no undoes that reading.
    /// An inner call that goes by the hypotheses has served. `closed`: it was handed nothing open.
    /// ended it has to name.
    /// For the audit of a group's text: the no that was passed in lists that hold this text.
    /// is read.
    /// It is a placeholder, or waits for one.
    /// no missing term.
    /// None: the reading is undone.
    /// only what is open outside the lists may still tell it something.
    /// The call waits in dropped lists for a blank that only the match of the outer call could have solved.
    /// The lists, or their call's work, have solved what was open before them.
    /// The nearest lists around go into no term.
    /// The no may become a yes when something is written out.
    /// The no of a call, or of a row that has ended, which stands at `cx`. `Ok`: that is in lists, and their row goes past it.
    /// The nos that were passed in the entry around.
    /// The number of the entry of these lists in which the text at `cx` stands.
    /// The same, asked by work in the lists; or the entry that is being read cannot end without that.
    /// The terms of s4 R4.13.8 that are judged when the lists have ended, but for the blanks of their entries.
    /// The terms of s4 R4.13.8 that can be judged before the lists end.
    /// The text is passed over with a note, unless a no was passed on terms that forbid it. `compared`: a check goes with it that needs
    /// To go on would pass a hole in `beside`, or what is not admitted, or leave text unread where all has to be read.
    /// What work on `text` waits for will not come. `unread`: where the text stands, if it is yet to be read; after a no in its entry
    /// Where a `let` that states this type reads its value. If that is no plain data, a no there is passed only if all text of the lists
    /// Where the lists began, if a no was passed in the entry around.
    /// Whether a no was passed in the entry around, in this text or before it.
    /// With more steps the inner call might serve, and the outer call could not have served as it is written.
    fn decide_outside(&mut self, k: usize) -> bool {
    fn entry_of_lists(&self, cx: Cx, k: usize) -> u32 {
    fn is_a_ceiling_that_stops(&self, it: &Passed) -> bool {
    fn is_a_form_or_a_row(&self, t: TmId) -> bool {
    fn is_passed_in_a_proof(&mut self, it: &Passed, entry: TmId) -> bool {
    fn is_whole_but_for_a_call(&mut self, first: &Passed, from: Mark, text: TmId) -> Res {
    fn might_turn(&mut self, it: &Passed, entry: TmId) -> bool {
    fn need_outside(&self, k: usize, from: Mark) -> bool {
    fn passed_around(&self, cx: Cx) -> impl Iterator<Item = &Passed> {
    fn would_hide_text(&self, it: &Passed, beside: TmId) -> bool {
    pub fn for_a_value(&mut self, cx: Cx, ty: Val) -> Cx {
    pub fn has_ended_before(&self, cx: Cx, e: TmId) -> bool {
    pub fn leave_undone(&mut self, cx: Cx, text: TmId, compared: bool) -> Res {
    pub fn no_that_hides(&self, text: TmId) -> Option<Finding> {
    pub fn waits_in_vain(&self, on: On, text: Option<TmId>, unread: Option<Cx>) -> bool {
    pub(in crate::task) fn asks_in_lists(&mut self, k: usize) -> Option<Asking> {
    pub(in crate::task) fn entry_of_a_row(
    pub(in crate::task) fn goes_into_no_term(&mut self, met: &Met) -> bool {
    pub(in crate::task) fn is_dropped(&self, cx: Cx) -> bool {
    pub(in crate::task) fn is_gone_past(&self, met: &Met) -> bool {
    pub(in crate::task) fn past_or_refused(&mut self, cx: Cx, met: &Rc<Met>, heard: Heard) -> Res {
    pub(in crate::task) fn waited_for_a_match(&mut self, met: &Met) -> bool {
    pub(in crate::task) fn was_asked_in_lists(
    pub(in crate::task) fn went_by_the_hypotheses(&mut self, k: usize, met: &Met, closed: bool) {
    pub(super) fn as_it_was_said(&self, it: &Passed) -> Finding {
    pub(super) fn drop_nothing_of_weight(&mut self, k: usize) -> bool {
    pub(super) fn first_no(&self, k: usize) -> Option<&Passed> {
    pub(super) fn hangs_on_no_term(&self, on: On) -> bool {
    pub(super) fn has_ended(&self, cx: Cx) -> Option<Mark> {
    pub(super) fn have_decided_outside(&self, k: usize) -> bool {
    pub(super) fn nos_passed_in(&self, k: usize) -> impl Iterator<Item = &Passed> {
    pub(super) fn note_as_not_read(&mut self, text: TmId) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! The no of a call inside a row's lists: when the row goes past it, and on what terms.
/// How much had been made, the lists, and the trial in which the text is read.
impl El<'_, '_> {
type Asking = (Mark, usize, Trial);
use antt_tree::call::{Form, No, Reads, Takes};
use antt_tree::finding::Matter;
use antt_tree::Finding;
use antt_tree::made::{NoteKind, OfACall};
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::{BlankId, Tm, Val};
use crate::call::Infers;
use crate::task::{Arg, Heard, Listed, Met, is_a_statement_at_sight, is_plainly_data};
use crate::text::Rule;
use crate::wait::{Because, Mark, On, Role, Trial};
use crate::{Cx, El, Res};
use std::rc::Rc;
use super::{Lists, Passed};
}
