// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What was tried, and the refusal that tells it.

use super::course::{AtHand, Call, Ended, SHARE};
use super::fit::{A_WAY, Instance, Rule};
use super::seeker::Ending;
use super::{Means, shapes};
use crate::added::*;
use crate::fields;
use crate::lemma::Lemma;
use crate::no::{Class, Fields, No, Part};
use antt_tree::finding::Kind;
use antt_values::{Name, Tag, Val};

/// How many lemmas that end as the goal does are named.
const ALIKE: usize = 3;

/// Why not every way was tried.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Bound {
    Depth,
    /// `fits`; whether a search with unknowns has ended by itself
    Count(bool),
    /// something was cut short
    Later,
    /// `grind` ran on
    Grind,
}

impl Bound {
    pub fn of(ended: Ended, unknowns: bool) -> Option<Bound> {
        match ended {
            Ended::Depth => Some(Bound::Depth),
            Ended::Fits => Some(Bound::Count(unknowns)),
            Ended::EveryWay | Ended::BrokeOff => None,
        }
    }

    /// As a finding's `Met`.
    fn part(self) -> Part {
        match self {
            Bound::Depth => Part::Word("Depth"),
            Bound::Count(unknowns) => {
                let way = unknowns.then_some(Part::Number(A_WAY.into()));
                Part::Form("Count", vec![("a_way_takes", way.unwrap_or(Part::Absent))])
            }
            Bound::Later => Part::Word("OfALaterSearch"),
            Bound::Grind => Part::Word("ByGrind"),
        }
    }
}

/// The first part that has no proof, by the fields that lead to it: its type and what is told of it; or the steps that were spent before it.
#[derive(Clone)]
pub(super) struct Left {
    pub path: Vec<Name>,
    came: Result<(Val, Fields), u64>,
}

impl Left {
    pub fn new(came: Result<(Val, Fields), u64>) -> Left {
        let path = Vec::new();
        Left { path, came }
    }
}

/// What the means at a goal have come to.
#[derive(Default)]
pub(super) struct Tried {
    pub passes: Vec<Part>,
    /// of the last search that ended by itself at a bound
    pub bound: Option<Bound>,
    /// the bound is told, and the refusal is still of the class "nothing found"
    pub bound_of_a_guess: bool,
    /// something broke off, was cut short or was left out
    pub cut_short: bool,
    /// a search with unknowns has ended by itself
    kept_unknowns: bool,
    /// the search under binders ran out at the call's own goal, with a rule fitted whole and inside
    pub second_fit_ran_out: bool,
    /// the fits ran out while a hypothesis that is listed bare counted twice
    pub counted_twice: bool,
    /// a guess was held back
    pub beside: bool,
    pub grind_refused: bool,
    pub grind_ran_on: bool,
    /// `grind` was asked after the parts
    pub asked_last: bool,
    /// the means of the last search that ran to its end
    pub has: Means,
    pub at_hand: AtHand,
    pub reads_under_binders: bool,
    /// the place of the pass that rewrites, and its end
    pub rewrote: Option<(usize, Ended)>,
    /// the equations have changed the goal
    pub rewriting_fits: bool,
    pub records_broke_off: bool,
    pub ran_to_the_end: bool,
    /// the parts may be searched for
    pub goes_on: bool,
    pub fields_left: Vec<Name>,
    pub left: Option<Left>,
    /// the goal as the last try has read it
    pub written_out: Option<Val>,
}

impl Tried {
    /// A search has ended so.
    pub fn notes(&mut self, ended: Ended, unknowns: bool) -> Ended {
        self.kept_unknowns |= unknowns && ended != Ended::BrokeOff;
        self.bound = match Bound::of(ended, unknowns).or(self.bound) {
            Some(Bound::Count(_)) => Some(Bound::Count(self.kept_unknowns)),
            it => it,
        };
        self.cut_short |= ended == Ended::BrokeOff;
        ended
    }

    pub fn met(&self) -> Option<Bound> {
        let grind = (self.grind_ran_on && !self.grind_refused).then_some(Bound::Grind);
        (grind.or(self.bound)).or(self.cut_short.then_some(Bound::Later))
    }

    /// What the refusal of the whole keeps of a part's.
    pub fn of_a_part(&self) -> Fields {
        let came_to = |form| {
            let its = |it: &Part| match it {
                Part::Form(name, fields) if *name == form => Some(fields.first()?.1.clone()),
                _ => None,
            };
            self.passes.iter().find_map(its).unwrap_or(Part::Absent)
        };
        vec![
            ("met", self.met().map_or(Part::Absent, Bound::part)),
            ("by_omega", came_to("Omega")),
            ("by_the_closure", came_to("Closure")),
        ]
    }
}

impl Call<'_, '_, '_> {
    /// What a call that breaks off from here on was deciding, and what it had come to.
    pub fn doing(&mut self, code: &'static str, goal: Val, tried: &Tried) {
        let found = Part::No(self.refusal(goal, tried));
        self.tc.doing = Part::Form(code, vec![("found", found)]);
    }

    fn entries(&self, mut which: impl FnMut(usize) -> bool) -> Vec<Part> {
        let all = self.list.listed.iter().enumerate();
        all.filter(|it| which(it.0)).map(|it| it.1.part()).collect()
    }

    /// As far as it needs no work that takes long.
    pub fn refusal(&mut self, goal: Val, tried: &Tried) -> Box<No> {
        let (cx, list, mut passes) = (self.tc.cx, self.list, tried.passes.clone());
        let left_out = self
            .rules
            .search
            .left_out
            .and_then(|it| list.listed.get(it));
        if let Some(lemma) = left_out {
            let forward = |it: &Part| matches!(it, Part::Form("Forward", _));
            let at = passes
                .iter()
                .position(forward)
                .map_or(passes.len(), |it| it + 1);
            passes.insert(
                at,
                Part::Form("AFactLeftOut", vec![("lemma", lemma.part())]),
            );
        }
        let mut last = goal;
        if let Some(left) = &tried.left {
            let path = Part::List(left.path.iter().map(|&it| Part::label(it)).collect());
