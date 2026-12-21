// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What goes on for ever (s4 §4.13): a ring of rounds, a term that is put back inside its own result, and an equation that fits its own
//! result.
//!
//! The last two ask whether a place lies at or beneath a place of the round before, by walking the two lines side by side. What is put at
//! a place may let an elimination fire that waits on it, so the place counts as that elimination. All this is looked at only for an
//! equation that has run for enough rounds.

use super::apply::Place;
use super::once;
use super::rounds::{Fired, may_name};
use crate::matcher::{Binds, Key, Var, Vars};
use crate::no::Part;
use crate::rules::{Equation, Gives, Round, Rules};
use crate::tc::Tc;
use crate::walk::Way;
use crate::written::{How, Written, same_node};
use antt_values::{Cx, Map, Node, Set, Tm};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

/// A goal that comes back is noticed up to this many rounds later.
const RING: usize = 8;
/// After how many rounds a term that is put back is refused; and if one of them read under binders, or the equation nests.
const PUT_BACK: usize = 3;
const NESTED: usize = 8;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Ring,
    PutsBack(usize),
    Nests,
}

/// How rounds go on for ever, and by which equations.
#[derive(Clone, PartialEq)]
pub struct Endless {
    kind: Kind,
    by: Vec<usize>,
}

impl Endless {
    /// As a finding's `ForEver`.
    pub fn part(&self, rules: &Rules) -> Part {
        let entry = ("entry", rules.entry(self.by[0]));
        let rounds = |n: usize| ("rounds", Part::Number(n as i128));
        match self.kind {
            Kind::Ring if self.by.len() == 1 => Part::Form("ComputesBack", vec![entry]),
            Kind::Ring => {
                let text = |n: usize| rules.listed_as(n).whole;
                let first = |&(k, &n): &(usize, &usize)| {
                    (self.by[..k].iter()).all(|&earlier| text(earlier) != text(n))
                };
                let once = self.by.iter().enumerate().filter(first);
                let entries = Part::List(once.map(|it| rules.entry(*it.1)).collect());
                Part::Form("UndoOneAnother", vec![("entries", entries)])
            }
            Kind::PutsBack(n) => Part::Form("PutsItsOwnTermBack", vec![entry, rounds(n)]),
            Kind::Nests => Part::Form("FitsItsOwnResult", vec![entry, rounds(NESTED)]),
        }
    }
}

/// What is remembered of one rewrite of an earlier round.
struct Step {
    equation: usize,
    at: Place,
    proof: Tm,
    put: Tm,
    end: Tm,
    way: Way,
    around: usize,
}

/// What the steps of one run share: the equation, and, unless it nests, the instance and its depth. (Under more binders it is another
/// term, and more may be at hand.)
type Run = (usize, Option<(Tm, u32)>);

impl Step {
    /// Of a later step that stands where this one stood: its place is this one's result, or both are function parts.
    fn leads_to(&self, tc: &mut Tc, written: &mut Written, later: &Step) -> bool {
        let (at, depth) = (later.at, self.at.cx.depth.max(later.at.cx.depth));
        self.at.part.is_some() && at.part.is_some() || {
            let place = written.of(tc, at.cx, (at.v, at.ty), How::Letter);
            let place = tc.m.shift(place, depth - at.cx.depth);
            let result = tc.m.shift(self.end, depth - self.at.cx.depth);
            written.alike(tc, result, place)
        }
    }

    fn key(&self, nests: bool) -> Run {
        let instance = (self.proof, self.at.cx.depth);
        (self.equation, (!nests).then_some(instance))
    }
}

/// A round that stands.
struct Past {
    round: Round,
    /// it was made with the reading under binders
    second: bool,
    /// the line's body, or the function of ↔ steps
    evidence: Tm,
    steps: Vec<Step>,
    /// of ↔ steps: the way to each place, with the number of the place around it
    ways: Vec<(Way, usize)>,
    /// for each of the tests in [`runs_on`]
    runs: [RefCell<Runs>; 3],
}

/// What is known of the runs that reach a round.
#[derive(Default)]
struct Runs {
    looked_at: Set<Run>,
    /// for each step of those, how many rounds in a row lead to it, its own included
    long: Map<usize, usize>,
    /// the steps that were looked at last, with their spots
    spots: Option<(Vec<usize>, Rc<Spots>)>,
}

/// What one rewriting remembers of its last rounds.
#[derive(Clone, Default)]
pub struct Watch {
    last: VecDeque<Rc<Past>>,
    /// of each kind of round, the last ones
    runs: Map<Round, VecDeque<Rc<Past>>>,
}

impl Watch {
    /// After a round that stands, over a type of `cx`. `evidence`: the body of its line, under the dimension, or its function.
    pub fn after(
        &mut self,
        tc: &mut Tc,
        rules: &mut Rules,
        (cx, round): (Cx, Round),
        evidence: Tm,
        (fired, ways): (&[Fired], Vec<(Way, usize)>),
    ) -> Option<Endless> {
        let step = |it: &Fired| Step {
            equation: it.equation,
            at: it.at,
            proof: it.by.proof,
            put: it.put,
            end: it.end,
            way: it.way,
            around: it.around,
        };
        let steps = fired.iter().map(step).collect();
        let now = Rc::new(Past {
            round,
            second: rules.rounds.second,
            evidence,
            steps,
            ways,
            runs: Default::default(),
        });
        let run = self.runs.entry(round).or_default();
        for (all, most) in [(&mut self.last, 2 * RING), (&mut *run, NESTED)] {
            all.push_back(now.clone());
            if all.len() > most {
                all.pop_front();
            }
        }
        tc.m.meter.walk(fired.len() as u64);
        let run = run.make_contiguous();
        ring(tc, rules, self.last.make_contiguous()).or_else(|| runs_on(tc, rules, cx, run))
    }
}

/// The last `2n` rounds are `n` rounds made twice.
fn ring(tc: &mut Tc, rules: &mut Rules, last: &[Rc<Past>]) -> Option<Endless> {
    let mut twice = |&n: &usize| {
        let (first, second) = last[last.len() - 2 * n..].split_at(n);
        let mut pairs = first.iter().zip(second);
        let alike = |(a, b): (&Rc<Past>, &Rc<Past>)| (a.round, a.evidence) == (b.round, b.evidence);
        // (a line does not show how its places were written)
        let mut written =
            |it: &Step| (rules.kept.written).of(tc, it.at.cx, (it.at.v, it.at.ty), How::Letter);
        pairs.clone().all(alike)
            && pairs
                .all(|(a, b)| (a.steps.iter().zip(&b.steps)).all(|(a, b)| written(a) == written(b)))
    };
    let n = (1..=last.len() / 2).find(|n| twice(n))?;
    let steps = last[last.len() - n..].iter().flat_map(|it| &it.steps);
    let (kind, by) = (Kind::Ring, once(steps.map(|it| it.equation)));
    Some(Endless { kind, by })
}

/// An equation has been applied to its own result in the last rounds of one kind.
fn runs_on(tc: &mut Tc, rules: &mut Rules, cx: Cx, run: &[Rc<Past>]) -> Option<Endless> {
    let tests = [
        (Kind::PutsBack(PUT_BACK), PUT_BACK),
        (Kind::Nests, NESTED),
        (Kind::PutsBack(NESTED), NESTED),
    ];
    for (test, (kind, rounds)) in tests.into_iter().enumerate() {
        let (last, nests) = (&run[run.len().checked_sub(rounds)?..], kind == Kind::Nests);
        let newest = &last[rounds - 1];
        let due = nests || last.iter().any(|it| it.second) == (rounds == NESTED);
        // those that each of the rounds has
        let steps = newest.steps.iter().filter(|_| due);
        let mut keys = Set::from_iter(steps.map(|it| it.key(nests)));
        for earlier in last[..rounds - 1].iter().rev() {
            let steps = earlier.steps.iter().filter(|_| !keys.is_empty());
            let made = Set::from_iter(steps.map(|it| it.key(nests)));
            keys.retain(|it| made.contains(it));
        }
        for it in newest.steps.iter().filter(|_| nests) {
            if keys.contains(&it.key(nests)) && !rules.nests(tc, cx, it.equation) {
                keys.remove(&it.key(nests));
            }
        }
        if keys.is_empty() {
            continue;
        }
        let reached = counted(tc, (cx, &mut rules.kept.written), last, &keys, (test, kind));
        let long = &newest.runs[test].borrow().long;
        let ended = |&k: &usize| long[&k] >= rounds;
        if let Some(k) = reached.into_iter().find(ended) {
            let by = vec![newest.steps[k].equation];
            return Some(Endless { kind, by });
        }
    }
    None
}

/// Notes the runs of these keys in the rounds that lack them. Gives the steps of the last round that carry a run on, from the left.
fn counted(
    tc: &mut Tc,
    (cx, written): (Cx, &mut Written),
    last: &[Rc<Past>],
    keys: &Set<Run>,
    (test, kind): (usize, Kind),
) -> Vec<usize> {
    let (nests, climbs) = (kind == Kind::Nests, kind != Kind::PutsBack(NESTED));
    let runs = |k: usize| &last[k].runs[test];
    let known = |&k: &usize| !keys.any(|it| !runs(k).borrow().looked_at.contains(it));
    let first = (0..last.len() - 1).rev().find(known).unwrap_or(0);
    let (mut before, mut reached) = (None::<(Vec<usize>, Rc<Spots>)>, Vec::new());
    for (k, new) in last.iter().enumerate().skip(first) {
        let concerned = |&j: &usize| keys.contains(&new.steps[j].key(nests));
        let wanted = Vec::from_iter((0..new.steps.len()).filter(concerned));
        let kept = (runs(k).borrow_mut().spots.take()).filter(|it| it.0 == wanted);
