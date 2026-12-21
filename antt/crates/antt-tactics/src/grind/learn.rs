// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a closed case teaches: its proof is a function of what the cases that it names have given, and serves wherever the same
//! is known.

use super::Search;
use super::cases::{Gives, Step};
use super::proof::{Of, P, Pf, Under};
use super::says::{Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::Head;
use crate::int::Int;
use antt_values::{Map, Val};
use std::rc::Rc;

/// The most cases that one lesson names.
const CASES: usize = 24;
/// Past twice as many lessons, so many are kept: those that name the fewest cases, the latest first.
const KEPT: usize = 192;

struct Lesson {
    /// the goal that it proves, or the empty type
    end: Result<St, Val>,
    /// the innermost place that it names beside these cases
    within: Under,
    from: Rc<[Step]>,
    by: P,
    /// two of `from` that were not known when last looked at
    open: [usize; 2],
}

#[derive(Default)]
pub struct Lessons {
    all: Vec<Lesson>,
    /// what they last said, and how things stood then
    said: Option<([usize; 5], Vec<Step>)>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Known {
    Yes,
    No,
    Open,
}

/// What the lessons say of the case at hand.
pub enum Taught {
    Proof(P),
    /// cases that would be closed at once
    Shut(Vec<Step>),
}

impl Search<'_, '_, '_> {
    /// Any proof of the goal serves, however it is found.
    pub fn learns(&mut self, goal: Goal) -> bool {
        self.how.means.learns
            || match self.says(goal.is) {
                Says::Empty | Says::Le(..) => true,
                Says::Eq(a, _) if self.is_a_number(a) => true,
                Says::Eq(..) if self.ground => self.is_plainly_a_proposition(goal.is),
                _ => false,
            }
    }

    /// Notes the lesson of `p`, which closes the case at hand. Gives the proof to use in its place.
    pub fn teaches(&mut self, goal: Goal, p: P) -> P {
        let last = self.way.path.last().expect("a case").place;
        let absurd = matches!(self.proofs.row(p).is, Pf::Absurd(..));
        if !self.proofs.names(p, last) || !(absurd || self.learns(goal)) {
            return p;
        }
        let empty = self.says(goal.is) == Says::Empty;
        let (body, end) = match self.proofs.row(p).is {
            Pf::Absurd(no, empty, _) => (no, Err(empty)),
            _ if empty => (p, Err(self.ty(goal.is))),
            _ => (p, Ok(goal.is)),
        };
        if let Pf::App(f, _) = self.proofs.row(body).is
            && self.lessons.all.iter().rev().take(1).any(|it| it.by == f)
        {
            return p;
        }
        let needs = Vec::from_iter(self.proofs.places(self.proofs.row(body).needs));
        self.toil(needs.len() as u64);
        let of_the_goal = self.needs_of(self.ty(goal.is));
        let of_the_goal = self.proofs.places(of_the_goal).next();
        let (mut from, mut within) = (Vec::<Step>::new(), Under(0));
        for &place in &needs {
            let at = self.way.path.binary_search_by_key(&place, |it| it.place);
            let step = at.ok().map(|k| self.way.path[k].clone());
            let step = step.filter(|_| Some(place) > of_the_goal);
            match step.filter(|_| from.iter().all(|it| !self.is_stated_over(it, place))) {
                Some(step) => from.push(step),
                None => {
                    within = place;
                    break;
                }
            }
        }
        self.toil((needs.len() + from.len() * from.len()) as u64);
        let around = self.way.path.iter().filter(|it| it.place > within).count();
        if from.is_empty() || from.len() > CASES || from.len() == around && around > 1 {
            return p;
        }
        let of = Of::Type(end.map_or_else(|empty| empty, |it| self.ty(it)));
        let by = (from.iter()).fold(body, |it, step| {
            self.lam(step.place, &step.vars, it, Of::Untold)
        });
        from.reverse();
        let own = Vec::from_iter(from.iter().flat_map(|it| it.vars.to_vec()));
        let own = Vec::from_iter(own.into_iter().map(|x| self.variable(x)));
        let open = [from.len() - 1, 0];
        self.lessons.all.push(Lesson {
            end,
            within,
            from: from.into(),
            by,
            open,
        });
        let it = self.app(by, &own, of);
        end.map_or_else(|empty| self.absurd((it, empty), self.ty(goal.is)), |_| it)
    }

    /// What the case gives is stated over the variables of that place.
    fn is_stated_over(&self, it: &Step, place: Under) -> bool {
        let names = |x| self.proofs.has(self.proofs.var(x).needs, place);
        it.vars.iter().any(|&x| names(x))
    }

    fn stands_in(&mut self, it: &Step) -> Known {
        let Gives::Itself = it.gives else {
            return self.is_known(&it.gives);
        };
        match self.way.path.iter().rfind(|step| step.of == it.of) {
            Some(step) if step.k == it.k => Known::Yes,
            Some(_) => Known::No,
            None => Known::Open,
        }
    }

    pub fn is_known(&mut self, it: &Gives) -> Known {
        match it {
            Gives::Form(n, c) => match self.form(*n) {
                Some(form) if self.head(form) == Head::Con(*c) => Known::Yes,
                Some(_) => Known::No,
                None => Known::Open,
            },
            Gives::Says(all) => all.iter().fold(Known::Yes, |so_far, &it| match so_far {
                Known::No => so_far,
                _ => match self.is_said(it) {
                    Known::Yes => so_far,
                    its => its,
                },
            }),
            Gives::Itself => Known::Open,
