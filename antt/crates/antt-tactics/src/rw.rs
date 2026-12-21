// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw` and `rw⁻¹` (s4 §4.13): each equation of the list in turn carries the goal, or the type of a term, along a line of types.

mod family;
mod givens;
mod head;
mod list;
pub mod open;
mod path;
mod place;
mod settle;
mod told;

use crate::no::{Class, Part};
use crate::simp::Closes;
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Binder, Cx, DefId, Level, Node, Sort, Tm, Val};
use list::List;

/// A call, between two of its equations.
struct Call {
    tactic: &'static str,
    /// it is `rw⁻¹`
    inverse: bool,
    /// it is `L at h`
    at_h: bool,
    /// it is `L t`
    has_a_rest: bool,
    /// the goal, or the type of `h`, as the equations so far have left it
    whole: Val,
    /// `whole` has not been checked for blanks yet, or the last equation has put in something open
    may_be_open: bool,
    list: List,
    /// a place was found by levels alone, or by the matcher's last try
    by_a_last_try: bool,
}

/// What an equation has done.
struct Step {
    /// a term of the call's context under one dimension
    line: Tm,
    level: Level,
    /// the right side was rewritten, so the type before stands at 1
    right: bool,
}

/// Runs `rw`, or `rw⁻¹` if `back`.
pub fn rw(tc: &mut Tc, given: Given, back: bool) -> Res<Made> {
    let tactic = if back { "rw⁻¹" } else { "rw" };
    let h = given.subjects.first().map(|it| tc.opened(it));
    let mut call = Call {
        tactic,
        inverse: back,
        at_h: h.is_some(),
        has_a_rest: !given.rests.is_empty(),
        whole: h.as_ref().map_or(tc.goal, |it| it.ty),
        may_be_open: true,
        list: List::read(tc, &given, tactic)?,
        by_a_last_try: false,
    };
    let made = call.made(tc, h.map(|it| it.term), given.rests.first().copied());
    told::at_the_end(tc, &mut call, made)
}

impl Call {
    fn made(&mut self, tc: &mut Tc, h: Option<Tm>, rest: Option<TmId>) -> Res<Made> {
        let mut steps = Vec::new();
        for k in 0..self.list.equations.len() {
            if !self.list.has_filled(k) {
                let path = settle::settled(tc, self, k)?;
                steps.push(family::step(tc, self, k, &path)?);
            }
        }
        let ends = [tc.mk(Node::Zero), tc.mk(Node::One)];
        // (from the type before the step to the type after it)
        let onward = |it: &Step| [ends[usize::from(it.right)], ends[usize::from(!it.right)]];
        if let Some(mut term) = h {
