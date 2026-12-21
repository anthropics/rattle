// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewriting as a rule: `simp`'s rounds rewrite the goal by the list's equations, and what is left is the rule's premise.

use super::Means;
use super::course::{Call, Ended};
use super::fit::Instance;
use super::proof::{Head, Proof};
use super::seeker::Seeker;
use super::table::{Asked, Table};
use crate::added::*;
use crate::lemma::Lemma;
use crate::no::{Part, Res};
use crate::rules::{Fact, Rules, Unfit};
use crate::simp::rounds::Short;
use crate::tc::Tc;
use antt_values::data::any_node;
use antt_values::{Cx, Entry, Name, Node, Set, Sort, Tm, Val};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// The rounds of one rewriting.
const ROUNDS: usize = 64;
/// How many equations, and how many premises that were wanted, a refusal names.
const NAMED: (usize, usize) = (8, 3);
/// The steps in which such a premise is written.
const TO_TELL: u64 = 10_000;

/// What the rewritings of an attempt keep.
#[derive(Default)]
pub struct State {
    /// the search that waits for the rounds
    paused: Option<Paused>,
    /// the equations have been read
    read: bool,
    /// the entries that end in a path and rewrite nothing, with why, and whether they are marked
    unfit: Vec<(usize, Part, bool)>,
    /// those that have fitted their own result
    looped: Vec<usize>,
    /// why goals were left as they stood
    stopped: Vec<(Short, Part)>,
    /// rounds were cut short at the search's count of steps
    cut: bool,
    /// the fits ran out under a premise of an equation
    pub(super) ran_out: bool,
    /// the searches have ended, so no stop is told any more
    pub(super) ended: bool,
    /// the equation, the goal if it is not the call's, and the premise
    wanted: Vec<(usize, Option<Tm>, Tm)>,
    /// what has been looked at for that
    asked: Set<((usize, Val, Val), bool)>,
    /// what the call's goal came to
    left: Option<Val>,
    /// the entries that have rewritten a goal
    applied: Vec<usize>,
    /// those of the search in hand that are no listed terms
    lemmas: Vec<usize>,
    /// a search that rewrites has proved its goal
    pub(super) proved: bool,
}

pub(super) struct Paused {
    table: Table,
    cx: Cx,
    goal: Val,
    place: usize,
    height: u32,
    /// no binder of a goal was entered on the way to the place
    own: bool,
    under_a_face: bool,
    asked: Asked,
}

impl Seeker<'_, '_, '_> {
    /// The rule from what the rounds leave of the goal, if they change it.
    pub(super) fn rewrites(
        &mut self,
        goal: Val,
        (place, height, own): (usize, u32, bool),
    ) -> Res<(Option<Instance>, Asked)> {
        let cx = self.cx;
        if !matches!(self.tc.m.sort_of(cx.depth, goal), Sort::Kan(_)) {
            return Ok((None, Asked::default()));
        }
        let marks = self.rules.marks();
        let clear = (vec![false; marks.0.len()], vec![false; marks.1.len()]);
        self.rules.search.rewriting.paused = Some(Paused {
            table: std::mem::take(&mut self.table),
            cx,
            goal,
            place,
            height,
            own,
            under_a_face: self.rules.under_a_face,
            asked: Asked::default(),
        });
        let mut stopped = None;
        let (came, used) = loop {
            self.rules.put_marks(clear.clone());
            let came = self.rules.rounds_of_their_own(self.tc, cx, goal)?;
            let used = self.rules.marks();
            let (stop, told) = match came {
                Ok(it) => break (Some(it), used),
                Err(Short::Refused(_)) => break (None, used),
                Err(Short::Rounds) => {
                    let rounds = ("rounds", Part::Number(ROUNDS as i128));
                    (Short::Rounds, Part::Form("AfterItsRounds", vec![rounds]))
                }
                Err(Short::Endless(it)) => {
                    let why = ("why", it.part(self.rules));
                    (Short::Endless(it), Part::Form("WouldNeverEnd", vec![why]))
                }
            };
            let again = matches!(stop, Short::Endless(_)) && self.bars(&used.0);
            stopped = stopped.or(Some((stop, told)));
            if !again {
                break (None, used);
            }
        };
        self.rules.put_marks(marks);
        let paused = (self.rules.search.rewriting.paused.take()).expect("it was put back");
        self.table = paused.table;
        let it = &mut self.rules.search.rewriting;
        it.cut |= std::mem::take(&mut self.rules.cut_at_the_count) && !it.ended;
        let changed = came.filter(|it| !it.0.is_empty() && !self.rules.spent);
        let Some((turns, left)) = changed else {
            self.rules.search.rewriting.stops(stopped);
            return Ok((None, paused.asked));
        };
        // (as it is written, with the projections of written records computed)
        let left = self.written(left);
        let left = self.tc.m.eval_in(cx.env, left);
        if goal == self.tc.goal {
            self.rules.search.rewriting.left = Some(left);
        }
        let zero = self.tc.m.level_nat(0);
        let x = self.tc.m.out().var(0);
        let back = self.tc.carried_back(cx, &turns, None, (x, 1));
        // (nobody looks at what the telescope ends in)
        let end = self.tc.mk(Node::Type(zero));
        let from = self.tc.m.out().pi(Name(0), x, end);
        let from = self.tc.m.eval_with(cx.env, &[left], from);
        let mut fitted = self.built((Head::Body(back), from, [true].into()), None);
        if let Some(it) = &mut fitted {
            it.uses = self.served(used);
        }
        Ok((fitted, paused.asked))
    }

    /// Bars the equations that were used and fit their own result. Whether there was one.
    fn bars(&mut self, used: &[bool]) -> bool {
        let had = self.rules.barred.len();
        for n in (0..used.len()).filter(|&n| used[n]) {
            if !self.rules.barred.contains(&n) && self.rules.nests(self.tc, self.cx, n) {
                self.rules.barred.push(n);
                let entry = self.rules.has.equations[n].of.entry;
                self.rules.search.rewriting.looped.push(entry);
            }
        }
        self.rules.barred.len() > had
    }

    /// The listed terms that serve with a rewriting. A lemma that has rewritten has served if the search finds a proof.
    fn served(&mut self, (equations, givens): (Vec<bool>, Vec<bool>)) -> Vec<usize> {
        let (has, listed) = (&self.rules.has, self.listed());
        let mut used = Vec::from_iter((0..listed).filter(|&k| givens[k]));
        for it in (has.equations.iter().zip(equations)).filter_map(|it| it.1.then_some(&it.0.of)) {
            let term = (0..listed).find(|&k| has.givens[k].entry == Some(it.entry));
            used.extend(term.iter().chain(&it.settled_by));
            self.rules.search.rewriting.applied.push(it.entry);
            (self.rules.search.rewriting.lemmas).extend(term.is_none().then_some(it.entry));
        }
        used
    }
}

impl State {
    /// Notes a premise that has no proof, if it can be shown where the call stands; or takes it off, once it has one.
    fn wants(&mut self, tc: &mut Tc, it: (usize, Val, Val), fails: bool) {
        let ((equation, goal, premise), call, here) = (it, tc.goal, tc.cx);
        if !fails && self.wanted.is_empty() || !self.asked.insert((it, fails)) {
            return;
        }
        let write = |tc: &mut Tc| {
            let of = tc.reading(here, goal)?;
            let another = goal != call && tc.reading(here, call) != Some(of);
            Some((another.then_some(of), tc.reading(here, premise)?))
        };
        let Some((of, premise)) = tc.for_a_note(TO_TELL, write).flatten() else {
            return;
        };
        let known = (self.wanted.iter()).position(|it| (it.0, it.2) == (equation, premise));
        match known {
            Some(k) if fails => self.wanted[k].1 = self.wanted[k].1.and(of),
            Some(k) => _ = self.wanted.remove(k),
            None if fails => self.wanted.push((equation, of, premise)),
            None => {}
        }
    }

    fn stops(&mut self, stop: Option<(Short, Part)>) {
        let same = |it: &(Short, Part), stop: &(Short, Part)| match (&it.0, &stop.0) {
            (Short::Endless(one), Short::Endless(other)) => one == other,
            (Short::Rounds, Short::Rounds) => true,
            _ => false,
        };
        let new = |stop: &_| !self.ended && !self.stopped.iter().any(|it| same(it, stop));
        let stop = stop.filter(new);
        self.stopped.extend(stop);
    }
}

/// The rounds that a search has begun ask that search for the premise `ty` of the equation that they try at a place of `cx`.
pub fn premise_of_a_rewriting(tc: &mut Tc, cx: Cx, rules: &mut Rules, ty: Val) -> Res<Option<Val>> {
    let Some(mut paused) = rules.search.rewriting.paused.take() else {
        return Ok(None);
    };
