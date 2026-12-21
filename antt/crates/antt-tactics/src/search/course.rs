// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of the means at a goal: a call that a cheap one proves pays for nothing later.

use super::forward::{Walked, Yielded};
use super::proof::{Beside, By, Head, Making, Proof};
use super::seeker::Seeker;
use super::words::{Bound, Tried};
use super::{List, Means, Met, OPTIONS, determined};
use crate::fields::Cut;
use crate::list::Is;
use crate::no::{Fields, No, Part};
use crate::rules::{Given as Term, Rules, quoted};
use crate::{Given, Made, Res, Tc};
use antt_tree::looks::ForATest;
use antt_values::{Map, Node, Tm, Val};

/// The steps that each search has, beginning with the one that has the fields.
pub(super) const SHARE: u64 = 1_000_000;
/// The same for building records and for going forward, at a part that is soon split further.
const SHORT: u64 = 10_000;
/// How many facts are made forward, at most.
const FACTS: u64 = 64;

/// A call of `search`. `rules` and `kept` are those of the attempt under way.
pub(super) struct Call<'c, 'a, 'h> {
    pub tc: &'c mut Tc<'a, 'h>,
    pub list: &'c List,
    pub rules: Rules,
    pub depth: u32,
    pub fits: u32,
    pub parts: u32,
    pub has_a_list: bool,
    pub asked: super::others::Asked,
    pub kept: Kept,
    /// the steps that the parts may take, and the count, without `omega`'s, at which the first began
    pub parts_have: (u64, Option<u64>),
}

/// What the goals of one attempt share.
#[derive(Default)]
pub(super) struct Kept {
    /// the step at which the attempt began, plus the steps of `grind` since
    pub began: u64,
    fields: Option<Walked>,
    yielded: Option<Yielded>,
    /// the fields and made facts that are not at hand
    aside: Vec<(Term, Beside)>,
}

/// How a search ended that found no proof.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Ended {
    EveryWay,
    Depth,
    Fits,
    BrokeOff,
}

impl Ended {
    /// As a finding's `Ended`.
    pub fn part(self, share: u64) -> Part {
        match self {
            Ended::BrokeOff => Part::Form("BrokeOff", vec![("after", Part::Number(share.into()))]),
            _ => Part::Word("FoundNothing"),
        }
    }
}

/// A proof, and the means that gave it, as the note on it says: `Omega`, `Grind`, `Closure`, `AnEmptyType`, `ItsParts`, or none.
pub(super) type Found = (Proof, &'static str);

/// What ends the course at a goal before its last means.
pub(super) enum Done {
    Found(Found),
    Refused(Box<No>),
}

impl From<Box<No>> for Done {
    fn from(no: Box<No>) -> Done {
        Done::Refused(no)
    }
}

/// `Ok`: there is no proof yet.
pub(super) type GoesOn<T = ()> = Result<T, Done>;

/// Whose goal it is.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Of {
    TheCall,
    APart {
        /// how many levels of parts are left to it
        levels: u32,
        /// by itself, before it was searched for as a part
        had_a_proof: bool,
        /// it or a part around it had one, so the steps of the parts do not bind it
        free: bool,
    },
}

/// How far the givens go: each takes in those before it.
#[derive(Clone, Copy, PartialEq, Default)]
pub(super) enum AtHand {
    #[default]
    Listed,
    Fields,
    Facts,
}

impl<'a, 'h> Call<'_, 'a, 'h> {
    pub fn seeker(&mut self) -> Seeker<'_, 'a, 'h> {
        let cx = self.tc.cx;
        Seeker::new(self.tc, &mut self.rules, cx)
    }

    /// For an attempt of its own.
    pub fn fresh_rules(&self) -> Rules {
        let mut rules = self.list.rules();
        (rules.search.own, rules.search.listed) = (true, self.list.givens.len());
        rules.late = Some(Default::default());
        rules
    }

    /// A share of steps or a count, lowered in proportion to `fits` below 1,000, to a tenth at most.
    pub fn share(&self, of: u64) -> u64 {
        of * u64::from(self.fits).clamp(100, 1_000) / 1_000
    }

    /// From now on a search breaks off after so many steps.
    pub fn gives(&mut self, steps: Option<u64>) {
        self.rules.give_up_at = steps.map_or(u64::MAX / 2, |it| self.tc.steps() + it);
        (self.rules.gave_up, self.rules.spent) = (false, false);
    }

    /// One search, with all of `fits`, until the step that `gives` has set.
    pub fn searches(&mut self, goal: Val, depth: u32, may: Means) -> Res<Result<Proof, Ended>> {
        (self.rules.left, self.rules.spent) = ((depth, self.fits), false);
        self.rules.search.may = may;
        let came = self.seeker().deepens(goal, depth)?;
        if self.rules.rewrites {
            self.has_rewritten(came.is_ok());
        }
        Ok(came.map_err(|bound| self.ended(bound)))
    }

    /// `bound` is as `Seeker::deepens` tells it.
    pub fn ended(&self, bound: Option<bool>) -> Ended {
        match bound {
            _ if self.rules.gave_up => Ended::BrokeOff,
            Some(true) => Ended::Fits,
            Some(false) => Ended::Depth,
            None => Ended::EveryWay,
        }
    }

    /// Leaves so much among the givens, and puts the other fields and made facts aside.
    pub fn puts(&mut self, it: AtHand) {
        self.rules
            .puts_at_hand(std::mem::take(&mut self.kept.aside));
        let fields = self.kept.fields.as_ref().map_or(0, |it| it.tried);
        match it {
            AtHand::Listed => self.kept.aside = self.rules.takes_back_from(0),
            AtHand::Fields => self.kept.aside = self.rules.takes_back_from(fields),
            AtHand::Facts => {}
        }
    }

    /// A bound of 0 lets no lemma be applied.
    pub fn applies_rules(&self) -> bool {
        self.depth > 0 && self.fits > 0
    }

    /// All that is tried before the later searches, on `self.rules` as they are handed in.
    pub fn attempt(&mut self, goal: Val) -> Res<Result<Found, Tried>> {
        let began = self.tc.steps();
        self.kept = Kept::default();
        self.kept.began = began;
        let came = self.whole_or_by_parts(goal, Of::TheCall)?;
        self.puts(AtHand::Facts);
        Ok(came)
    }

    /// Takes over what the tactic that was asked has come to.
    fn asked(&mut self, tried: &mut Tried, found: Option<Found>) -> GoesOn {
        tried.cut_short |= std::mem::take(&mut self.asked.cut);
        tried.grind_ran_on |= std::mem::take(&mut self.asked.grind_ran_on);
        found.map_or(Ok(()), |it| Err(Done::Found(it)))
    }

    pub fn asks_grind_for(&mut self, goal: Val, tried: &mut Tried) -> GoesOn {
        let told = tried.passes.len();
        // (at `fits 0` it is not asked, and that is a bound to tell)
        if self.fits == 0 && !self.list.arith.is_empty() && tried.met().is_none() {
            tried.bound = Some(Bound::Count(false));
        }
        let from = self.tc.steps();
        let found = self.asks_grind(goal, &mut tried.passes)?;
        self.kept.began += self.tc.steps().saturating_sub(from);
        tried.grind_refused = tried.passes.len() > told;
        self.asked(tried, found)
    }

    /// A search of the goal's course, until the step that `gives` has set. It notes its bound.
    fn tries(&mut self, goal: Val, may: Means, tried: &mut Tried) -> GoesOn<Ended> {
        let came = self.searches(goal, self.depth, may)?;
        let ended = came.map_or_else(Ok, |proof| Err(Done::Found((proof, ""))))?;
        tried.counted_twice |= ended == Ended::Fits && self.rules.search.met.listed_twice;
        Ok(tried.notes(ended, may.unknowns))
    }

    /// The same, told as the pass `name`, which had `share`.
    fn passes(
        &mut self,
        (name, share): (&'static str, u64),
        goal: Val,
        may: Means,
        tried: &mut Tried,
    ) -> GoesOn<Ended> {
        let ended = self.tries(goal, may, tried)?;
        (tried.passes).push(Part::Form(name, vec![("ended", ended.part(share))]));
        Ok(ended)
    }

    /// The means at a goal, in order, up to rewriting.
    pub fn means(&mut self, goal: Val, of: Of, tried: &mut Tried) -> GoesOn {
        let Some(broke_off) = self.first_means(goal, of == Of::TheCall, tried)? else {
            return Ok(());
        };
        let short = !broke_off
            && matches!(
                of,
                Of::APart {
                    levels: 1..,
                    had_a_proof: false,
                    ..
                }
            )
            && self.has_parts(goal)
            && self.fitting(goal, tried, true).is_empty();
        let share = self.share(if short { SHORT } else { SHARE });
        let mut has = Means {
            unknowns: true,
            ..Means::default()
        };
        if self.rules.search.met.record {
            let for_a_test = self.tc.looks.for_a_test(ForATest::StepsForRecords);
            self.gives(Some(for_a_test.unwrap_or(share)));
            has.records = true;
            let ended = self.passes(("BuildingRecords", share), goal, has, tried)?;
            tried.records_broke_off = ended == Ended::BrokeOff;
            has.records = !tried.records_broke_off;
            tried.has = has;
        }
        tried.at_hand = AtHand::Fields;
        let forward = self.applies_rules() && (short || !tried.records_broke_off);
        let broke_off = forward && self.goes_forward(goal, (has, share), tried)? || broke_off;
        if broke_off || tried.records_broke_off || short {
            tried.cut_short = true;
            tried.goes_on = short || tried.records_broke_off;
            tried.has.records &= !short;
            return Ok(());
        }
        (has.records, has.any_premise) = (true, true);
        for (name, congruence) in [("EveryPremise", false), ("Congruence", true)] {
            has.congruence = congruence;
            let wanted = match congruence {
                true => self.rules.search.met.path,
                false => self.rules.search.met.later_premises,
            };
            if wanted && self.applies_rules() {
                self.gives(Some(share));
                if self.passes((name, share), goal, has, tried)? == Ended::BrokeOff {
                    return Ok(());
                }
                tried.has = has;
            }
