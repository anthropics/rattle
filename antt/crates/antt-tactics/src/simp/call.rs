// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The call: its first rounds, the later attempts in their order, and the last tries.

use super::Kept;
use super::apply::Why;
use super::rounds::{Came, Plan, Seen, Short};
use super::told::names_of;
use crate::added::*;
use crate::fields;
use crate::lemma::Lemma;
use crate::matcher::{HeldBack, Last};
use crate::no::{Class, Part};
use crate::rules::{Equation, Equations, Gives, Listed, Lists, Marks, Role, Rules};
use crate::rw::kan_goal;
use crate::tc::{not_too_deep, up_to};
use crate::written::{How, Written};
use crate::{Given, Made, No, Res, Tc, walk};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::globals::Field;
use antt_values::limit::limit;
use antt_values::{DefId, Level, Limit, Set, Tm, Val, View};
use std::rc::Rc;

/// The steps of a short look, and of an attempt at another reading of the goal.
pub(super) const A_LOOK: u64 = 100_000;
const ANOTHER_READING: u64 = 1_000_000;

pub(super) struct Call {
    pub lists: Lists,
    opened: Rc<[DefId]>,
    pub listed: Rc<[Listed]>,
    pub roles: Vec<Role>,
    /// the term of `at h`
    pub subject: Option<Tm>,
    rest: Option<TmId>,
    /// what is rewritten, and its level if some equation is a path
    pub whole: Val,
    level: Option<Level>,
    kept: Kept,
    /// the steps of the first rounds
    first_steps: u64,
    /// by which of the two rules of `walk::settled` the goal has been written out
    settled: [bool; 2],
}

/// Rounds from the start, with what they leave to be told.
pub(super) struct Attempt {
    pub rules: Rules,
    pub came: Came,
    pub seen: Seen,
    /// as they were when it ended
    pub marks: Marks,
}

impl Attempt {
    fn is_at_rest(&self) -> bool {
        self.came.is_ok()
    }

    /// At rest, with nothing rewritten.
    fn is_idle(&self) -> bool {
        matches!(&self.came, Ok((turns, _)) if turns.is_empty())
    }

    fn left(&self) -> Option<Val> {
        self.came.as_ref().ok().map(|it| it.1)
    }
}

pub fn simp(tc: &mut Tc, given: Given) -> Res<Made> {
    let mut call = Call::read(tc, &given)?;
    let first = call.first_rounds(tc)?;
    let standing = call.later_attempts(tc, first);
    call.answer(tc, standing)
}

impl Call {
    fn read(tc: &mut Tc, given: &Given) -> Res<Call> {
        let items = Vec::from_iter(given.list.iter().flatten());
        let read = tc.entries(&items, given.list_at, false, None)?;
        let subject = given.subjects.first().map(|it| tc.opened(it));
        let whole = subject.as_ref().map_or(tc.goal, |it| it.ty);
        let whole = tc.determined(tc.cx, whole).map_err(|open| {
            let (kind, class) = (Kind::RewriteUndetermined, Class::NotDeterminedYet);
            let (rewrites, what) = names_of(subject.is_some());
            let shown = Part::Open(Part::Val(tc.cx, whole).into(), what);
            No::new(
                kind,
                class,
                "simp-what-it-rewrites-is-not-determined",
                tc.at,
            )
            .with("rewrites", Part::Word(rewrites))
            .with("refusal", shown)
            .about(open)
        })?;
        let by_paths = read.equations.iter().any(|it| it.gives == Gives::Path);
        let level = match by_paths {
            true => Some(kan_goal(tc, "simp", subject.is_some(), whole)?),
            false => None,
        };
        let mut equations = read.equations;
        if let Some(h) = given.subjects.first().map(|it| tc.function(it).term) {
            equations.retain(|it| it.gives != Gives::Proof || !is_itself(tc, it, h));
        }
        Ok(Call {
            lists: Lists {
                equations: Rc::new(Equations::new(tc, equations)),
                givens: read.givens,
                facts: read.facts.into(),
            },
            opened: read.opened.into(),
            listed: read.listed.into(),
            roles: read.roles,
            subject: subject.map(|it| it.term),
            rest: given.rests.first().copied(),
            whole,
            level,
            kept: Kept::default(),
            first_steps: 0,
            settled: [false; 2],
        })
    }

    /// It is a bare `simp L`.
    fn closes(&self) -> bool {
        self.subject.is_none() && self.rest.is_none()
    }

    /// Something was rewritten, and a bare call is closed.
    fn serves(&self, it: &Attempt) -> bool {
        it.is_at_rest() && !it.is_idle() && (!self.closes() || it.seen.closed.is_some())
    }

    pub fn plan(&self) -> Plan {
        Plan {
            forward: self.subject.is_some(),
            closes: self.closes(),
            late: true,
            whole: names_of(self.subject.is_some()).1,
            ..Plan::default()
        }
    }

    /// `fired`: calls are also taken at what their clauses have computed to.
    pub fn attempt(&mut self, tc: &mut Tc, from: Val, plan: &Plan, fired: bool) -> Res<Attempt> {
        let (lists, listed) = (self.lists.clone(), self.listed.clone());
        let mut rules = Rules::of(lists, self.opened.clone(), listed);
        (rules.has.givens.iter()).for_each(|it| it.filled.set(false));
        rules.kept = std::mem::take(&mut self.kept);
        rules.kept.forget_the_equations();
        rules.at_what_fired = Rc::new(HeldBack::new(fired));
        let (came, seen) = rules.rounds(tc, (tc.cx, from), plan)?;
        self.kept = std::mem::take(&mut rules.kept);
        let marks = rules.marks();
        Ok(Attempt {
            rules,
            came,
            seen,
            marks,
        })
    }

    /// An attempt on steps of its own. `None`: it broke off.
    fn later(&mut self, tc: &mut Tc, steps: u64, plan: &Plan, fired: bool) -> Option<Res<Attempt>> {
        tc.counts_anew();
        tc.a_later_step(steps, |tc| self.attempt(tc, self.whole, plan, fired))
    }

    /// It takes the place of `standing` if it serves.
    fn instead(&self, standing: &mut Attempt, made: Option<Res<Attempt>>) {
        if let Some(Ok(it)) = made
            && self.serves(&it)
        {
            *standing = it;
        }
    }

    /// Those of a bare call may at first leave out look-ups inside `⦃ ⦄`, and begin anew if that does not close the goal.
    fn first_rounds(&mut self, tc: &mut Tc) -> Res<Attempt> {
        let (whole, mut began, room) = (self.whole, tc.steps(), tc.room());
        let mut plan = self.plan();
        if !self.closes() {
            let made = self.attempt(tc, whole, &plan, false);
            self.first_steps = tc.steps() - began;
            return made;
        }
        let read = tc.read_by_others() || tc.stands.unfoldable || tc.stands.in_a_type;
        let brackets = |it: &Equation| !it.in_brackets.is_empty();
        if self.lists.equations.iter().any(brackets)
            && !(read || tc.may_wait() || tc.has_less_room())
        {
            (plan.not_inside, plan.a_try_until) = (Some(began + A_LOOK), began + room / 5 * 2);
        }
        let (marks, notes) = (tc.marks(), tc.notes.len());
        let made = match plan.not_inside {
            Some(_) => not_too_deep(tc, |tc| tc, |tc| self.below_the_ceiling(tc, &plan)),
            None => Some(self.below_the_ceiling(tc, &plan)),
        };
        let lacked = std::mem::take(&mut tc.matcher.lacked) > 0;
        let mut made = match made {
            Some(made) if !lacked => made.transpose()?,
            Some(Some(Ok(it))) => self.closed_soon(tc, it),
            None if !lacked => limit(Limit::Nesting),
            _ => None,
        };
        let mut in_vain = 0;
        if lacked && made.is_none() {
            in_vain = tc.steps() - began;
            tc.notes.truncate(notes);
            tc.gives_back(in_vain);
            tc.counts_anew();
            tc.m.price_terms_anew();
            tc.put_back(marks);
            (plan.not_inside, tc.refused_a_line, began) = (None, false, tc.steps());
            made = self.below_the_ceiling(tc, &plan).transpose()?;
        }
        self.first_steps = in_vain + tc.steps() - began;
        if let Some(made) = made.or_else(|| self.past_the_ceiling(tc, plan, room)) {
            return Ok(made);
        }
        loop {
            // (the ceiling breaks this off, and refuses the call by what it was doing)
            tc.spend(tc.room() + 1);
        }
    }

    /// After a refused line, rounds over the calls as they are written, on a hundredth of the call's `room` more.
    fn past_the_ceiling(&mut self, tc: &mut Tc, mut plan: Plan, room: u64) -> Option<Attempt> {
        (tc.refused_a_line && tc.may_try_again()).then_some(())?;
        let share = tc.allows_more(room / 100 * 2) / 2;
        (plan.held, plan.late, plan.not_inside) = (true, false, None);
        let as_written = |tc: &mut Tc| {
            let made = (!self.holds_data(tc)).then(|| self.attempt(tc, self.whole, &plan, false));
            made?.ok()
        };
        let made = tc.within(share, as_written).flatten();
        made.filter(|it| self.serves(it))
    }

    /// `None`: the rounds have met the call's ceiling.
    fn below_the_ceiling(&mut self, tc: &mut Tc, plan: &Plan) -> Option<Res<Attempt>> {
        let (steps, whole) = (tc.room().saturating_sub(1), self.whole);
        let work = |tc: &mut Tc| self.attempt(tc, whole, plan, false);
        up_to(tc, &|tc| tc, (steps, false), work)
    }

    /// Rounds that have left a place out stand only if what they leave, at rest or at the end of their share, is soon seen to be closed.
    fn closed_soon(&self, tc: &mut Tc, mut it: Attempt) -> Option<Attempt> {
        let left = it.left().filter(|_| !it.is_idle())?;
        let closed = |tc: &mut Tc| tc.a_look(A_LOOK, |tc| tc.refl(tc.cx, left)).flatten();
        it.seen.closed = Some(it.seen.closed.or_else(|| closed(tc))?);
        Some(it)
    }

    /// Whether what is rewritten may hold data; yes, if a look does not tell.
    fn holds_data(&self, tc: &mut Tc) -> bool {
        let look = |tc: &mut Tc| antt_refiner::may_hold_data(tc.m, tc.cx, self.whole);
        tc.a_look(A_LOOK, look).unwrap_or(true)
    }

    /// In the order of s4 §4.13, each only if what stands does not serve.
    fn later_attempts(&mut self, tc: &mut Tc, first: Attempt) -> Attempt {
        let mut standing = first;
        if !self.serves(&standing) && standing.rules.at_what_fired.wanted.get() {
            let made = self.later(tc, ANOTHER_READING, &self.plan(), true);
