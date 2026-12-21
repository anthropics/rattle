// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The splits that a case may make, and which comes first.

use super::cases::{Gives, Step};
use super::learn::{Known, Taught};
use super::near::FAR;
use super::proof::P;
use super::says::{Says, St};
use super::search::{Goal, UNROLLS};
use super::terms::{self, Head, N};
use super::told::Count;
use super::trail::{Now, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
use antt_values::cube::INDICES;
use antt_values::value::OPEN;
use antt_values::{Kind, Map, Node, Set, Sort, Tm, View};
use std::rc::Rc;

/// The most terms of recursive types that are split on the way to a case.
const UNROLLED: u64 = 24;
/// The steps of an early inversion, and of all that fail.
const A_GLANCE: u64 = 3_000;
const GLANCES: u64 = 20_000;

undone! {
    pub struct Splits {
        /// the sums at hand below this place need no split, nor do those in `sums_done`
        sums: Number,
        pub sums_done: Once<usize>,
        /// how many of the terms in sight have been gone through
        seen: Number,
        /// the matches among them that wait (`waiting`)
        matches: Now<Rc<[(N, N)]>>,
        /// for a field that a split has bound: the term that was split
        pub field_of: Table<N, N>,
        /// the terms that have been split on
        split: Once<N>,
        /// matches that have told all that they can, and those that `invert_matches` has gone through
        pub settled: Once<N>,
        pub asked: Once<N>,
        /// terms of which one constructor is left
        pub forced: Stack<N>,
        /// splits whose cases have been gone through for common bounds, and proofs in families that have been split
        pub bounded: Once<Split>,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Split {
    /// a sum at hand
    Sum(St, P),
    /// a term of a data type, by its constructors
    Term(N),
    /// a proof in a family, each case of which knows how the indices match the constructor's
    Family(St, P),
    /// `a ≤ b`, or `b < a`
    Order(N, N),
    /// `a ≡ b`, or `a ≢ b`, of numbers
    Equal(N, N),
}

pub enum Next {
    /// something was added with no split
    More,
    Proved(P),
    /// the split, and whether it branches
    Split(Split, bool),
    Nothing,
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// the most records that a part of a goal has opened, for the parts after it
    pub opened: usize,
    small: Map<St, bool>,
    recurs: Map<N, bool>,
    kinds: Map<N, [bool; 2]>,
    pub branches: Map<N, Rc<[super::forced::Branch]>>,
    /// splits in whose cases no order was found, and the steps that the look for bounds has taken in vain
    pub unbounded: Set<Split>,
    pub in_vain: u64,
    pub denials: [Option<(Tm, usize)>; 3],
    /// for each split whose cases were all closed with what they gave: when that was last; and the last such split, with the number
    /// of cases around it
    served: Map<Split, u32>,
    last: Option<(Split, usize)>,
    /// how often the splits have been begun anew, which tells their order
    pub round: u32,
    /// what early inversions have taken in vain
    glanced: u64,
}

impl Search<'_, '_, '_> {
    /// `asked`: the split for which the goal asks.
    pub fn choose_a_split(&mut self, goal: Goal, asked: Option<Split>) -> Try<Next> {
        let learns = self.learns(goal);
        let (sums, forced) = match self.with_no_branch(goal, learns) {
            Ok(left) => left,
            Err(next) => return Ok(next),
        };
        let (premise, awaited) = (self.a_premise_asks(), self.awaited());
        let [asked, premise] = [asked, premise].map(|it| self.unless_made(it, goal));
        if self.bound_all_cases(goal, &sums, &awaited)? {
            return Ok(Next::More);
        } else if !self.witnesses.by_name.0
            && let Some(it) = self.stands_before_the_goal(goal)?
            && self.way.path.iter().all(|step| step.of != it)
        {
            return Ok(Next::Split(it, true));
        }
        let term = |n| Next::Split(Split::Term(n), !forced.contains(&n));
        if let Some(Split::Term(n)) = asked
            && !(self.how.means.holds_back || self.witnesses.by_name.0)
            && let Some(it) = self.would_tell(n)
            && self.way.path.iter().all(|step| step.of != it)
        {
            return Ok(Next::Split(it, true));
        }
        if let Some(Split::Term(n)) = premise
            && learns
            && sums.is_empty()
            && self.has_two_constants(n)
        {
            return Ok(term(n));
        }
        if learns && sums.len() + awaited.len() + usize::from(asked.is_some()) > 1 {
            // (a field deep in a side of the goal waits for the matches that may tell it)
            let inside = matches!((asked, self.says(goal.is)), (Some(Split::Term(n)), Says::Eq(a, b))
                if !(self.same(n, a) || self.same(n, b)));
            let own = if inside { FAR - 1 } else { 0 };
            let mut best = asked.map(|it| ((u32::MAX, own, 0, 0), Ok(it)));
            let mut offer = |rank, it| best = best.filter(|had| had.0 <= rank).or(Some((rank, it)));
            for &k in &sums {
                let (says, by) = self.facts.sums[k];
                let (served, terms) = (self.served(Split::Sum(says, by)), self.sides_named(says));
                // (a sum in a side of the sum that was split last is the rest of that split)
                let rest = (self.way.path.last()).is_some_and(|it| {
                    matches!(it.of, Split::Sum(..)) && self.proofs.names(by, it.place)
                });
                let far = if rest { 0 } else { self.distance(goal, &terms) };
                let idle = far == FAR && !terms.is_empty();
                offer((if idle { served } else { 0 }, far, 0, served), Err(k));
            }
            if let Some(it @ (Split::Order(a, b) | Split::Equal(a, b))) = premise {
                offer((u32::MAX, self.distance(goal, &[a, b]), 1, 0), Ok(it));
            }
            let on = premise.and_then(|it| {
                if let Split::Term(n) = it {
                    Some(n)
                } else {
                    None
                }
            });
            for n in on.into_iter().chain(awaited.iter().copied()) {
                let last = 2 + u32::from(self.is_compare(n));
                let rank = (
                    self.served(Split::Term(n)),
                    self.distance(goal, &[n]),
                    last,
                    self.node(n).height,
                );
                offer(rank, Ok(Split::Term(n)));
            }
            match best.filter(|it| it.0.1 != FAR || it.0.0 != u32::MAX) {
                Some((_, Err(k))) => return Ok(self.a_sum(k, true)),
                Some((_, Ok(Split::Term(n)))) => {
                    // (equal arguments near the goal go ahead in every other round)
                    let waits = self.of_splits.round.is_multiple_of(2) || self.witnesses.by_name.0;
                    let first = match waits || asked == Some(Split::Term(n)) {
                        true => None,
                        false => self.arguments_to_equate()?,
                    };
                    return Ok(match first {
                        Some(Ok(())) => Next::More,
                        Some(Err(it @ Split::Equal(a, b)))
                            if self.distance(goal, &[a, b]) != FAR =>
                        {
                            Next::Split(it, true)
                        }
                        _ => term(self.further_in(n)),
                    });
                }
                Some((_, Ok(it))) => return Ok(Next::Split(it, true)),
                _ => {}
            }
        }
        if let Some(&k) = sums.first() {
            return Ok(self.a_sum(k, true));
        }
        // (the sides of a sum turn on it, and its cases bring no term)
        if let Some(Split::Term(n)) = asked
            && self.says(goal.is) == Says::Sum
            && self.has_two_constants(n)
        {
            return Ok(term(n));
        }
        let asked = asked.or(premise);
        let lowest = self.lowest(awaited, asked.is_some());
        if self.witnesses.by_name.0 {
            let on_data = asked.filter(|it| matches!(it, Split::Term(_)));
            let near = |it: &Split| match *it {
                Split::Order(a, b) | Split::Equal(a, b) => self.distance(goal, &[a, b]) != FAR,
                _ => false,
            };
            let it = (on_data.or(premise.filter(near))).or(lowest.map(Split::Term));
            return Ok(it.map_or(Next::Nothing, |it| Next::Split(it, true)));
        }
        if let Some(it) = asked {
            let lower = lowest.filter(|&n| self.node(n).height < self.height_of(it));
            let lower = lower.filter(|&n| !self.is_compare(n));
            return Ok(lower.map_or(Next::Split(it, true), term));
        }
        if let Some(it) = self.a_denial_asks() {
            return Ok(Next::Split(it, true));
        }
        Ok(match (self.arguments_to_equate()?, lowest) {
            (Some(Ok(())), _) => Next::More,
            (Some(Err(_)), Some(n)) if learns && self.has_two_constants(n) => term(n),
            (Some(Err(it)), _) => Next::Split(it, true),
            (None, Some(n)) => term(n),
            (None, None) => (self.a_join_asks()).map_or(Next::Nothing, |it| Next::Split(it, true)),
        })
    }

    /// The cases of `compare`, by which numbers are split above `Type 0`, state neither the order nor the denial that was asked for, so
    /// such a split is made once on the way to a case.
    pub fn unless_made(&mut self, it: Option<Split>, goal: Goal) -> Option<Split> {
        it.filter(|&it| {
            !matches!(it, Split::Order(..) | Split::Equal(..))
                || self.is_small(goal.is)
                || self.way.path.iter().all(|step| step.of != it)
        })
    }

    /// `Err`: what needs no branch. Else the sums that need a split, and the terms of which one constructor is left.
    pub fn with_no_branch(
        &mut self,
        goal: Goal,
        learns: bool,
    ) -> Result<(Vec<usize>, Vec<N>), Next> {
        let shut = match self.taught(goal) {
            Taught::Proof(p) => return Err(Next::Proved(p)),
            Taught::Shut(all) => all,
        };
        let forced = self.splits.forced.iter().copied();
        let forced = Vec::from_iter(forced.filter(|&n| self.form(n).is_none()));
        let flat = (forced.iter()).find(|&&n| self.is_flat(n) && self.further_in(n) == n);
        let flat = flat.map(|&n| Split::Term(n));
        if let Some(it) = flat.or_else(|| self.all_but_settled(&shut, goal).filter(|_| learns)) {
            return Err(Next::Split(it, false));
        }
        let sums = self.sums_to_split(&shut, learns);
        Ok((sums.map_err(|k| self.a_sum(k, false))?, forced))
    }

    /// The sums at hand that may need a split, by their places.
    pub fn open_sums(&mut self) -> Vec<usize> {
        while self.splits.sums_done.contains(&self.splits.sums.at()) {
            self.splits.sums.0 += 1;
        }
        let all = self.splits.sums.at()..self.facts.sums.len();
        self.toil(all.len() as u64);
        all.filter(|k| !self.splits.sums_done.contains(k)).collect()
    }

    /// Those of which no side is known. `Err`: one with a single side left, which goes ahead of others if the order is `free`.
    fn sums_to_split(&mut self, shut: &[Step], free: bool) -> Result<Vec<usize>, usize> {
        let mut all = Vec::new();
        for k in self.open_sums() {
            let (says, by) = self.facts.sums[k];
            let (mut left, mut holds) = (0, false);
            self.toil(shut.len() as u64 / 8);
            for (j, side) in self.sides(says).iter().enumerate() {
                let known = side.clone().map(|it| self.is_known(&Gives::Says(it)));
                let is_shut = shut.iter().any(|it| match &it.gives {
                    Gives::Says(all) => Some(all) == side.as_ref(),
                    _ => (it.of, it.k) == (Split::Sum(says, by), j),
                });
                holds |= known == Some(Known::Yes);
                left += usize::from(known != Some(Known::No) && !is_shut);
            }
            if holds && !self.is_a_term_in_sight(says, by) {
                self.splits.sums_done.insert(k);
            } else if left <= 1 && (free || all.is_empty()) {
                return Err(k);
            } else {
                all.push(k);
            }
            if !free && !all.is_empty() {
                break;
            }
        }
        Ok(all)
    }

    fn a_sum(&mut self, k: usize, branches: bool) -> Next {
        let (says, by) = self.facts.sums[k];
        self.splits.sums_done.insert(k);
        Next::Split(Split::Sum(says, by), branches)
    }

    /// The term on which `n` waits, and so on down: by the round, while that has no more cases or is the first enumeration, not at all, or
    /// all the way. A test is split ahead of its `compare`.
    pub fn further_in(&mut self, mut n: N) -> N {
        let cases = |s: &mut Self, n| {
            let ty = s.type_head(n);
            s.data_of(ty).map_or((usize::MAX, false), |(data, _)| {
                (
                    data.cons.len(),
                    data.cons.iter().all(|c| c.fields.is_empty()),
                )
            })
        };
        for _ in 0..self.node(n).height.max(64) {
            let on = self.awaited_by(n);
            let stays = match self.of_splits.round % 3 {
                0 => {
                    // (an enumeration's cases bring no new term)
                    let (inner, outer) = (cases(self, on), cases(self, n));
                    inner.0 > outer.0 && (outer.1 || !inner.1)
                }
                way => way == 1,
            };
            if on == n || self.is_compare(on) || stays {
                break;
            }
            n = on;
        }
        n
    }

    /// The term on which a term of this class waits; else `n` itself.
    pub fn awaited_by(&mut self, n: N) -> N {
        let (mut todo, mut left) = (vec![n], 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            for m in self.class(it) {
                match self.head(m) {
                    Head::App | Head::Proj(_) => todo.push(self.kid(m, 0)),
                    Head::Elim(_) if let Some(on) = self.waits_for(m) => {
                        return on;
