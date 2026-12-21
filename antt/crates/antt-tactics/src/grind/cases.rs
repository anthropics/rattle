// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cases of a split: what each binds and knows, and the proof that is made of theirs.

use super::facts::From;
use super::plain::no_value;
use super::proof::{Case, Cases, Of, P, Pf, Under, V};
use super::says::St;
use super::search::Goal;
use super::splits::{Next, Split};
use super::sums::added_up;
use super::terms::{Brought, N};
use super::told::Count;
use super::{Search, Stop, Try};
use crate::omega::kit::K;
use crate::omega::write::{Exs, Node as Ex};
use antt_values::cube::INDICES;
use antt_values::{ConId, Lenv, Name, Scope, Val, View};
use std::rc::Rc;

/// The count of splits in a search, and how deep they may nest.
const SPLITS: u64 = 600;
const DEPTH: u64 = 60;
/// The steps in which to see that a record asks for no value.
const A_LOOK: u64 = 5_000;
/// All cases of a round as a number, of which each case has its part.
pub const WHOLE: u64 = 1 << 60;
/// From so many cases on, a split takes long in any order.
const WIDE: u64 = 32;

/// A split as it is made.
#[derive(Clone)]
pub enum Shape {
    /// the eliminator of `ty` at `on`; with a term, each case knows that it is the constructor at the fields
    Data {
        on: P,
        ty: Val,
        term: Option<N>,
        sum: Option<St>,
        cons: Vec<u32>,
    },
    Order(N, N),
    Equal(N, N),
}

/// A case that has been entered.
#[derive(Clone)]
pub struct Step {
    pub place: Under,
    /// what it binds: an order or an equation; or the fields, the equations of the indices, and last that of the term if there is one
    pub vars: Rc<[V]>,
    pub gives: Gives,
    pub of: Split,
    pub k: usize,
}

/// What another case has to know to stand in for this one.
#[derive(Clone)]
pub enum Gives {
    Form(N, ConId),
    Says(Rc<[St]>),
    /// it has to be a case of the same split
    Itself,
}

/// How to prove part number k, and the whole from the proofs of the parts.
pub type Parts<'x, S> = (
    &'x dyn Fn(&mut S, usize) -> Try<P>,
    &'x dyn Fn(&mut S, Vec<P>) -> P,
);
pub type Closes<'x, S> = &'x mut dyn FnMut(&mut S) -> Try<P>;

impl Shape {
    pub fn len(&self) -> usize {
        match self {
            Shape::Data { cons, .. } => cons.len(),
            _ => 2,
        }
    }
}

impl Search<'_, '_, '_> {
    /// Proves the goal in each case, with all means.
    pub fn split(&mut self, it: Split, goal: Goal) -> Try<P> {
        self.probe();
        self.split_so(it, goal, true)
    }

    /// `branches`: more than one case may stay open, so the split counts.
    pub fn split_so(&mut self, it: Split, goal: Goal, branches: bool) -> Try<P> {
        self.probe();
        if branches {
            self.used.splits += 1;
            let too_deep = self.is_too_deep();
            let few = (1..self.used.splits).contains(&self.way.last_split.0)
                || self.tries == 0 && self.steps() > self.round.1 && !self.gets_on();
            if too_deep || few || self.used.splits > self.most(SPLITS) {
                self.met.wants.wide |= self.tries == 0 && self.may_fit_wider();
                return Err(Stop::Count(Count::Splits { too_deep }));
            }
        }
        let (cases, made) = (
            self.shape(it, goal.is).len().max(1) as u64,
            self.used.splits,
        );
        self.in_each_case(it, (goal.is, true), &mut |s| {
            s.way.depth.0 += u64::from(branches);
            s.tries_wait_again();
            if branches {
                let (k, [done, part]) = (s.way.path.last().expect("a case").k, *s.way.done.get());
                s.way.wide.0 |= part == WHOLE && cases >= WIDE;
                // (a sum whose other sides closed with no split has not branched; but a lemma may feed itself by such sums)
                let given = |by| !matches!(s.proofs.row(by).is, Pf::App(..));
                let last = k > 0 && k as u64 + 1 == cases;
                let last = last && matches!(it, Split::Sum(_, by) if given(by));
                let alone = u64::from(last && s.used.splits == made);
                (s.way.alone.0, s.used.splits) = (s.way.alone.0 + alone, s.used.splits - alone);
                let part = part / cases;
                s.way.done.set([done + k as u64 * part, part]);
            }
            let p = s.close(goal)?;
            Ok(s.teaches(goal, p))
        })
    }

    /// At the pace since it was last asked, the cases that are left take no more than eight times as long; or, under a first split of
    /// many cases, no more than half the steps that are left. Then the round is given as much again as it has taken.
    fn gets_on(&mut self) -> bool {
        let (done, took) = (self.way.done.get()[0], self.steps() - self.round.0);
        let since = done.saturating_sub(std::mem::replace(&mut self.round.2, done));
        let times = (self.until.saturating_sub(self.steps()) / took.max(1)).max(8);
        let on = since >= (WHOLE - done) / if self.way.wide.0 { times } else { 8 };
        self.round.1 += u64::from(on) * took;
        on
    }

    pub fn is_too_deep(&mut self) -> bool {
        let too_deep = !self.ground && self.way.depth.0 - self.way.alone.0 >= self.tc.more(DEPTH);
        if too_deep {
            self.cut(Count::Splits { too_deep });
        }
        too_deep
    }

    /// A case that is proved without what the split gave proves the goal alone.
    /// `searches`: its cases tell something of its term, so it is noted as having served.
    pub fn in_each_case(
        &mut self,
        it: Split,
        (goal, searches): (St, bool),
        close: Closes<Self>,
    ) -> Try<P> {
        self.probe();
        let ty = self.ty(goal);
        let (shape, mut each) = (self.shape(it, goal), Vec::new());
        for k in 0..shape.len() {
            let (step, p) = self.under(|s, place| {
                let step = s.enter(it, &shape, k, place)?;
                Ok((step, close(s)?))
            })?;
            if !self.proofs.names(p, step.place) {
                return Ok(p);
            }
            each.push((step, p));
        }
        if searches {
            self.note_served(it);
        }
        Ok(self.by_each_case(&shape, ty, each))
    }

    /// Proves `whole` from so many parts, each from the same facts. The records that one part has opened, the splits that it has left
    /// with one case and the split that it needed serve those after it.
    pub fn part_by_part(
        &mut self,
        whole: St,
        parts: usize,
        mut done: Vec<P>,
        how: Parts<Self>,
    ) -> Try<P> {
        self.probe();
        let goal = Goal {
            is: whole,
            part: whole,
        };
        let any = |s: &mut Self| {
            let (cx, ty, kit) = (s.cx, s.ty(whole), &s.kit);
            s.how.means.unread && s.tc.a_look(A_LOOK, |tc| no_value(tc, kit, cx, ty)) == Some(true)
        };
        let shares = (self.learns(goal) || any(self)) && !self.witnesses.unopened.0;
        while done.len() < parts {
            let mut next = Next::More;
            while shares && !done.is_empty() && matches!(next, Next::More) {
                self.settle()?;
                let due = self.facts.opened.at() < self.of_splits.opened;
                next = match self.clash() {
                    Some(no) => Next::Proved(self.absurd(no, self.ty(whole))),
                    None if let Some(p) = self.at_hand(whole) => Next::Proved(p),
                    None if due && self.open_a_layer()? || self.invert_matches()? => Next::More,
                    None if self.conclude()? => Next::More,
                    None => (self.with_no_branch(goal, true).err()).unwrap_or(Next::Nothing),
                };
            }
            if shares && matches!(next, Next::Nothing) && parts - done.len() > 1 {
                next = (self.the_last_that_served()).map_or(next, |it| Next::Split(it, true));
            }
            match next {
                Next::Proved(p) => return Ok(p),
                Next::Split(it, branches) => {
                    self.way.depth.0 += u64::from(branches);
                    let rest = &mut |s: &mut Self| s.part_by_part(whole, parts, done.clone(), how);
                    return self.in_each_case(it, (whole, true), rest);
                }
                _ => done.push(self.under(|s, _| how.0(s, done.len()))?),
            }
        }
