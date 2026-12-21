// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The means for one statement, the cheap ones first; and the later steps of a call.

use super::hand::{Id, Laid};
use super::lemmas::{Ask, Round, Taken};
use super::proof::Pf;
use super::read::{Atom, Stated};
use super::rules::Lemma;
use super::solve::{Came, FIRST, How, Hyp, Seen, Stop};
use super::{Call, told};
use crate::Res;
use crate::fields::Cut;
use crate::int::Int;
use antt_values::{Cx, Tm, Val};
use std::rc::Rc;

/// The steps past the counts, and those of a late step.
pub const PAST: u64 = 1_000_000;
/// The share of the functions at hand.
pub const FUNCTIONS: u64 = 250_000;

/// What the later steps have turned on, and what is left to them.
#[derive(Default)]
pub struct Later {
    /// functions at hand turn a goal
    pub turns: bool,
    wide: u8,
    /// an attempt has met what each of the wider readings serves
    pub met_for_wide: [bool; 3],
    /// a sum was not proved from which a side had been dropped
    pub dropped_a_side: bool,
    /// the steps that are left past the counts, for the listed lemmas, and for the functions at hand
    pub past: u64,
    pub lemmas: u64,
    pub functions: u64,
    /// lemmas and rules are used
    pub by_lemmas: bool,
}

/// How an attempt ended with no proof.
#[derive(Clone)]
pub enum Ended {
    Fails(Vec<(Atom, Int)>),
    Stopped(Stop),
}

#[derive(Clone)]
pub struct Refusal {
    pub ended: Ended,
    pub seen: Rc<Seen>,
    pub laid: Laid,
    pub multiplying: Option<usize>,
    pub splitting: Option<Stop>,
    pub at_atoms: Option<AtAtoms>,
    pub gave_up: bool,
    pub sums_left_out: usize,
    /// a count has left something out, or the solver has stopped
    cut: bool,
}

#[derive(Clone, Default)]
pub struct AtAtoms {
    pub wanted: Vec<Val>,
    pub fitted: bool,
    pub cut: bool,
    pub stopped: Option<Stop>,
    pub no_levels: Vec<u32>,
    pub no_instance: bool,
    /// the functions at hand have served in the attempt that is told
    pub by_functions: bool,
}

impl Refusal {
    pub fn wants_a_premise(&self) -> bool {
        (self.at_atoms.as_ref()).is_some_and(|it| !it.wanted.is_empty())
    }
}

/// A statement after the means that need no lemma.
#[derive(Clone)]
pub struct Base {
    hyps: Vec<Hyp>,
    how: How,
    no: Refusal,
}

type Tried<T> = Result<T, Pf>;

impl Call<'_, '_, '_> {
    /// The passes of a call. After a later step the earlier refusal stands, but for one of a part that was not read.
    pub fn all_passes(&mut self) -> Res<Tm> {
        let mut no = match self.pass() {
            Err(no) if no.looked() || no.code == told::NOT_READ => no,
            done => return done,
        };
        self.tc.has_refused(&no);
        // (not for a side that was dropped from a sum: which side holds is no choice for what the list does not name)
        if no.code == told::NOT_READ && self.a_function_may_turn && !self.later.dropped_a_side {
            self.later.turns = true;
            match self.pass() {
                Err(its) if its.code == told::NOT_READ => no = self.did_not_enter(no),
                Err(its) => no = its,
                done => return done,
            }
        }
        if no.code == told::NOT_READ && !self.later.dropped_a_side {
            return Err(no);
        }
        if self.for_search {
            return Err(no);
        }
        self.later_steps().ok_or(no)
    }

    fn again(&mut self, past: u64) -> Option<Tm> {
        (self.later.past, self.later.functions) = (past, FUNCTIONS);
        self.tc.counts_anew();
        self.pass().ok()
    }

    fn within<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (place, binders) = (self.place.mark(), self.hand.binders.len());
        let steps = self.tc.for_a_step(steps);
        let done = crate::tc::within(self, |it| it.tc, steps, work);
        if done.is_none() {
            self.place.back_to(place);
            self.hand.binders.truncate(binders);
        }
        done
    }

    fn later_steps(&mut self) -> Option<Tm> {
        if self.lemmas.late.each_atom.wanted.get() {
            self.lemmas.late.each_atom.on = true;
            if let done @ Some(_) = self.again(PAST) {
                return done;
            }
        }
        for wide in 1..=3 {
            if self.later.met_for_wide[wide - 1] {
                self.later.wide = wide as u8;
                let steps = if wide == 3 { PAST } else { u64::MAX };
                if let Some(done @ Some(_)) = self.within(steps, |it| it.again(0)) {
                    return done;
                }
            }
        }
        let wide = std::mem::take(&mut self.later.wide);
        if self.lemmas.late.fired.wanted.get() {
            self.lemmas.late.fired.on = true;
            self.asks_the_rules_again();
            self.bases.clear();
            let both = |it: &mut Self| {
                it.again(PAST).or_else(|| {
                    it.later.wide = wide;
                    (wide > 0).then(|| it.again(0))?
                })
            };
            if let Some(done @ Some(_)) = self.within(PAST, both) {
                return done;
            }
            self.later.wide = 0;
        }
        (self.lemmas.late.writings.wanted.get() && self.tc.may_try_again()).then_some(())?;
        self.lemmas.late.writings.on = true;
        self.within(PAST, |it| it.again(PAST))?
    }

    /// Within the counts; and if they have left something out, past them.
    pub fn by_all_means(&mut self, cx: Cx, says: Stated, ty: Val) -> Result<Pf, Box<Refusal>> {
        if let Some(proof) = self.at_sight(cx, says) {
            return Ok(proof);
        }
        let mut no = match self.ladder(cx, (says, ty), true) {
            Ok(no) => no,
            Err(proof) => return Ok(proof),
        };
        if !no.cut || self.for_search || self.later.wide > 0 {
            return Err(no.into());
        }
        let (from, left) = (self.tc.steps(), self.later.past);
        let past = self.within(left, |it| it.ladder(cx, (says, ty), false));
        self.later.past = left.saturating_sub(self.tc.steps() - from);
        match past {
            Some(Err(proof)) => return Ok(proof),
            Some(Ok(
                its @ Refusal {
                    ended: Ended::Fails(_),
                    ..
                },
            )) => no = its,
            _ => no.gave_up = true,
        }
        Err(no.into())
    }

    pub fn tried(
        &mut self,
        cx: Cx,
        it: (Stated, Val),
        hyps: &[Hyp],
        how: How,
    ) -> Tried<(Ended, Rc<Seen>)> {
        let (ended, seen) = match self.attempt(cx, it.0, hyps, how) {
            Came::Proof(proof) => return Err(proof),
            Came::Fails(values, seen) => (Ended::Fails(values), seen),
            Came::Stopped(stop, seen) => (Ended::Stopped(stop), seen),
        };
        Ok((ended, Rc::from(seen)))
    }
