// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The searches of a call, in their order. A *course* is a first search with the searches that are made after its refusal.
//!
//! Means that a first search leaves out come in two ways. Where a case is left open they are switched on in place, on a share of
//! steps ([`Search::with_more_means`]). Where a count has ended the search, or a means bears on how terms are read, a new search is made.

use super::facts::Chains;
use super::keys::{Lemma, Source};
use super::proof::P;
use super::search::Goal;
use super::told::{self, Count};
use super::{
    Bounds, Call, Closed, ForASearch, GENERATIONS, STEPS, Search, Stop, Try, list, plain, probe,
};
use crate::matcher::HeldBack;
use crate::no::{No, Part};
use crate::omega::kit::{self, Kit, Piece};
use crate::{Given, Made, Res, Tc};
use antt_tree::call::Follows;
use antt_values::{Cx, Tm, Val};
use std::rc::Rc;

/// By how many steps one computation may overrun a search: of `grind`, of `grind_qf`, and of `search`'s question.
const MARGIN: [u64; 3] = [1_740_000, 500_000, 740_000];
/// A larger `steps n` counts as this.
const MOST: u64 = 12_800_000;
/// How deep the computations of a try may nest.
const DEEP: u32 = 30_000;
/// The most steps of a search that reads records or counts chains in another way: after a count has ended the first, and after the
/// first has come to an open case past a count.
const AFTER_A_COUNT: [u64; 2] = [300_000, 60_000];
/// The steps in which to see whether reading code by its parts may serve.
const A_LOOK: u64 = 100_000;
/// A further search is made only if so many steps are left.
const KEPT: u64 = 500_000;

/// The steps, counts and means of one search.
#[derive(Clone, Copy)]
pub struct How {
    pub steps: u64,
    /// the thousandths of the usual counts that it has
    pub share: u64,
    /// how long a chain of instances may grow
    pub chain: u8,
    pub means: Means,
    /// values are checked where a case stays open
    pub checks: bool,
    /// its refusal may be told
    pub tells: bool,
    /// more means may be switched on in an open case
    pub goes_on: bool,
    /// a probe tries the call of `grind_qf` that it offers
    pub offers: bool,
}

/// The means that are not always on.
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Means {
    /// each congruence through code is checked, and no line is written as a call
    pub careful: bool,
    /// code is read over all parts that name none of its binders
    pub parts: bool,
    /// `λ x. f x` is left as it is written
    pub long_functions: bool,
    /// values are read far down
    pub far: bool,
    /// code is read deeper inside other code
    pub deep_code: bool,
    /// of a hypothesis that is not determined, the fields that are determined serve alone
    pub determined: bool,
    /// how chains of records are read
    pub chains: Chains,
    /// records that are merely lifted above `Type 0` wait, as large ones do
    pub lifted_wait: bool,
    /// cases inside cases do not lengthen a chain of instances
    pub flat_cases: bool,
    /// a try or an instance that nests deep is given up
    pub shallow: bool,
    /// all proofs of a type that ends in an empty type are one term, as they are to the kernel
    pub one_proof: bool,
    /// all closed cases teach, and not only absurd ones
    pub learns: bool,
    /// no other text reads the term
    pub unread: bool,
    /// other text reads the term, and the goal asks for a value: means that could change the value wait
    pub holds_back: bool,
    /// laws at instances that have unfolded, factors written out, the step of a power, far pairs compared
    pub more: bool,
    /// keys fit more terms, and more still
    pub wide: bool,
    pub widest: bool,
    /// powers are opened by their exponents
    pub exponents: bool,
    /// truncations are opened, and proofs joined
    pub proofs: bool,
}

/// What a search has met, by which later ones are asked for.
#[derive(Clone, Copy, Default)]
pub struct Met {
    /// the count that cut a reading short
    pub unread: Option<Count>,
    /// a record was sought by its name in vain, where keys might have fitted more terms
    pub a_name_waits: bool,
    /// a split for a key's sake did not close an equation as a whole
    pub not_whole: bool,
    /// one computation ran on, and was broken off
    pub a_break: bool,
    /// two terms that were wanted equal differed in what may be proofs
    pub proofs_apart: bool,
    /// the last way of reading chains of records that would make a difference, and whether a merely lifted record was met
    pub chains: Chains,
    pub lifted: bool,
    /// what the refusal is to say of truncations and proofs
    pub advice: Option<&'static str>,
    /// the count that cut work short while a value was chosen, so that no later one was tried
    pub choice_cut: Option<Count>,
    /// the choice that failed last was cut, and the next may be tried all the same
    pub passed_a_cut: bool,
    /// more means were tried in an open case
    pub went_on: bool,
    /// a lemma that the list itself names had no instance
    pub unused: bool,
    /// a call of the text that a key names has computed to another match
    pub a_call_fired: bool,
    /// a factor was written out only after splits
    pub written_late: bool,
    /// the means that might serve
    pub wants: Means,
}

impl Search<'_, '_, '_> {
    /// A count that `steps n` scales; `grind_qf` has none.
    pub fn most(&self, usual: u64) -> u64 {
        match self.ground {
            true => u64::MAX,
            false => self.tc.more(usual * self.how.share / 1_000),
        }
    }

    /// A number that changes when more means are switched on, so that what was tried once in a case is tried again.
    pub fn epoch(&self) -> u64 {
        let it = &self.how.means;
        let on = [it.more, it.wide, it.widest, it.exponents, it.proofs];
        on.into_iter().filter(|&it| it).count() as u64
    }

    /// What `work` gives, unless it nests too deep; the caller then puts the case back. If the term could depend on what is given up,
    /// the whole search ends.
    pub fn unless_deep<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (shallow, meter) = (self.how.means.shallow, &mut self.tc.m.meter);
        let fits = |n: u32, bit: u32| match meter.may_nest(n | 1 << bit) {
            true => n | 1 << bit,
            false => n,
        };
        let room = (0..20).rev().fold(0, fits);
        let outer = (meter.mark().1 + 3 * room).div_ceil(3);
        meter.nests_at_most(if shallow {
            outer - room + room.min(DEEP)
        } else {
            outer
        });
        let reach = self.tc.reach.len();
        let work = || crate::tc::not_too_deep(self, |it| it.tc, work);
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
        self.tc.m.meter.nests_at_most(outer);
        self.tc.reach.truncate(reach);
        let done = done.unwrap_or_else(|it| std::panic::resume_unwind(it));
        if done.is_none() {
            self.broken.at(Count::Nesting);
        }
        if done.is_none() && !shallow {
            (self.met.wants.shallow, self.how.means.shallow) = (true, self.call.is_plain(self.tc));
            if !self.how.means.shallow {
                antt_values::limit::limit(antt_values::Limit::Nesting)
            }
        }
        done
    }

    /// The text around is to be read once more, and may then give another term, so the late means wait for that.
    pub fn is_read_again(&mut self) -> bool {
        self.tc.follows().any(Follows::A_READING) && !self.call.is_plain(self.tc)
    }

    /// Tries the means that the search has left out so far, in a case that has no others left. One that serves stays on.
    pub fn with_more_means(&mut self, goal: Goal, first: Stop) -> Try<P> {
        let fails = first.is_final();
        if fails || self.tries > 0 || !self.how.goes_on || self.met.a_break || self.is_read_again()
        {
            return Err(first);
        }
        self.met.wants.wide |= self.may_fit_wider();
        self.met.wants.proofs |= !self.call.for_search && self.a_level_is_said();
        self.met.went_on = true;
        let part = self.how.steps / 16;
        let stages: [(fn(&mut Means) -> &mut bool, u64); 5] = [
            (|it| &mut it.more, part),
            (|it| &mut it.wide, 15_000),
            (|it| &mut it.widest, 15_000),
            (|it| &mut it.exponents, part),
            (|it| &mut it.proofs, 50_000 * self.how.share / 1_000),
        ];
        let (before, until) = (self.how.means, self.until);
        // (`search`'s question has the first alone)
        let due = if self.call.for_search {
            1
        } else {
            stages.len()
        };
        for (which, steps) in stages.into_iter().take(due) {
            if !*which(&mut self.met.wants) || std::mem::replace(which(&mut self.how.means), true) {
                continue;
            }
            self.how.means.more |= !self.ground;
            let held = std::mem::take(&mut self.how.means.holds_back);
            let truncated = self.has_a_shut_truncation() || self.truncates(goal.is).is_some();
            let idle = self.how.means.proofs && !(truncated || self.a_level_is_said());
            let steps = match (held, idle) {
                (true, _) => self.how.steps,
                (_, true) => steps.min(15_000),
                _ => steps,
            };
            self.until = until.max(self.steps() + self.tc.for_a_step(steps));
            // (the last keys and unrolling may serve once proofs are joined)
            if held || self.how.means.proofs {
                self.spent_late[if held { 0 } else { 2 }..].fill(0);
            }
            let done = self.a_stage(steps, |it| it.close(goal));
            if let Ok(p) = done {
                self.until = self.steps() + self.tc.for_a_step(self.how.steps);
                self.first_no = self.first_no.take().or(Some(self.refusal(first)));
                return Ok(p);
            } else if done.as_ref().is_err_and(Stop::is_final) {
                return done;
            }
            self.until = until;
        }
        self.how.means = before;
        self.met.advice = match self.has_a_shut_truncation() {
            true => Some("grind-a-truncation-is-shut"),
            false => (self.proofs_stay_apart()).then_some("grind-proofs-keep-two-apart"),
        };
        Err(first)
    }
}

/// How a search has ended with no term to give.
struct Ended {
    no: Box<No>,
    met: Met,
    fault: Option<Fault>,
}

/// What is wrong with the proof that it found.
#[derive(PartialEq)]
enum Fault {
    IllTyped,
    /// it names something that is not determined
    Open,
}

/// Makes one search, and checks the term that it finds.
fn one_search(tc: &mut Tc, call: &Call, how: &How, margin: u64) -> Result<Tm, Ended> {
    let most = tc.for_a_step(how.steps + margin);
    let spells = tc.m.reads_empty_types;
    tc.m.reads_empty_types &= !how.means.one_proof;
    let mut s = Search::new(
        tc,
        call,
        How {
            steps: how.steps.min(most),
            ..*how
        },
    );
    let run = |s: &mut Search| crate::tc::within(s, |it| it.tc, most, Search::run);
    let reach = s.tc.reach.len();
    let done = crate::tc::not_too_deep(&mut s, |it| it.tc, run);
    s.tc.reach.truncate(reach);
    s.tc.m.reads_empty_types = spells;
    s.met.a_break |= !matches!(done, Some(Some(_)));
    let done = done.unwrap_or(Some(Err(Stop::Count(Count::Nesting))));
    let (proof, term) = match done.unwrap_or(Err(Stop::Count(Count::Steps))) {
        Ok(it) => it,
        Err(stop) => {
            let no = s.refusal(stop);
            let no = s.first_no.take().filter(|_| !no.goal_fails).unwrap_or(no);
            let listed = |it: &&Rc<Lemma>| matches!(it.of, Source::List(k) if !call.list[k as usize].by_a_set);
            let unused = |it: &Rc<Lemma>| !s.was_taken(it.number);
            s.met.unused = s.all_lemmas().iter().filter(listed).any(unused);
            if !(no.goal_fails || s.met.a_break) {
                s.how.means.shallow = true;
                s.met.wants.parts = s
                    .a_try(A_LOOK, |it| Ok(it.codes_may_meet()))
                    .unwrap_or(false);
            }
            let (met, fault) = (s.met, None);
            return Err(Ended { no, met, fault });
        }
    };
    let term = s.tc.m.zonk(call.cx, term);
    if let Some(open) = s.tc.m.first_in_term(term) {
        let what = match call.ground {
            true => "the proof that `grind_qf` has found",
            false => "the proof that `grind` has found",
        };
        let no = match s.is_heard() {
            true => No::not_determined(s.tc.at, Part::Tm(call.cx, term), what).about(open),
            // (`first_of` goes on to its next call)
            false => told::ill_typed(s.tc, call, term),
        };
        let (met, fault) = (s.met, Some(Fault::Open));
        return Err(Ended { no, met, fault });
    }
    let checked = match (call.cx, call.goal) == (s.tc.cx, s.tc.goal) {
        true => s.tc.check_the_proof(term),
        false => s.tc.check_what_is_made(call.cx, term, call.goal),
    };
    if checked.is_err() {
        let no = told::ill_typed(s.tc, call, term);
        let (met, fault) = (s.met, Some(Fault::IllTyped));
        return Err(Ended { no, met, fault });
    }
    if call.chose_past_a_cut.get() && (call.cx, call.goal) == (s.tc.cx, s.tc.goal) {
        let chosen = ("chosen", Part::Tm(call.cx, term));
        s.tc.note(s.tc.at, "chose-data", vec![chosen]);
    }
    probe::offer(s, proof);
    Ok(term)
}

/// When a new search is made: after a count; after any refusal if any term serves; the same as a last try; if nothing follows
/// the refusal.
#[derive(Clone, Copy)]
enum When {
    Cut,
    Refused,
    Last,
    Alone,
}

/// All searches of one course.
fn a_course(tc: &mut Tc, call: &Call, asked: How) -> Result<Tm, Ended> {
    tc.m.meter.probe();
    let (grind, text, began) = (!call.ground, !call.for_search, tc.steps());
    let margin = MARGIN[if text { call.ground.into() } else { 2 }];
    let (first, mut how) = (one_search(tc, call, &asked, margin), asked);
    let first = match first {
        Err(it) if !it.no.goal_fails => it,
        done => return done,
    };
    if text && how.tells {
        tc.has_refused(&first.no);
    }
    let (took, whole, base) = (tc.steps() - began, how.steps, how.means);
    (how.checks, how.tells) = (false, false);
    let [ill_typed, open] = [Fault::IllTyped, Fault::Open].map(|it| first.fault == Some(it));
    if text && (ill_typed && !base.careful || open && !base.determined) {
        let careful = base.careful || ill_typed;
        let determined = open || tc.m.open_blanks() != [0; 2];
