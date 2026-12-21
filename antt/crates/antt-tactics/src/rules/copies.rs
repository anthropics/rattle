// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The copies of a lemma: one for each choice of givens that fit its arguments at declared record types.

use super::{Copied, Given, Premise, Unopened, bare_lambda};
use crate::fields::declared_record;
use crate::lemma::{Arg, argument_of, open_of};
use crate::matcher::{Binds, Var, Vars};
use crate::tc::Tc;
use antt_values::{Level, RecId, Set, Val};
use std::rc::Rc;

/// A lemma's arguments, all open, and what its type ends in.
pub type Laid = (Vec<Arg>, Val);

/// The givens whose types are declared records.
pub fn at_records(tc: &mut Tc, givens: &[Given]) -> Vec<(usize, RecId)> {
    let at = |(n, it): (usize, &Given)| {
        let ty = tc.m.force(it.ty);
        Some((n, declared_record(tc.m, ty)?))
    };
    givens.iter().enumerate().filter_map(at).collect()
}

/// Givens for some of the arguments, with what their types show.
#[derive(Clone, Default)]
struct Choice {
    values: Vec<Option<Val>>,
    /// the values that cannot be held to their types yet
    waits: Vec<bool>,
    levels: Vec<(u32, Level)>,
    by: Vec<usize>,
}

/// A given whose type fits an argument's.
struct Fit {
    given: usize,
    /// what the type shows outside binders
    plain: Binds,
    /// and under them; `None`: there it does not fit
    deep: Option<Binds>,
}

fn fit(tc: &mut Tc, vars: Vars, wanted: Val, (given, its): (usize, Val)) -> Option<Fit> {
    let (cx, mut plain) = (tc.cx, Binds::default());
    if !tc.instance(cx, vars, (wanted, its), &mut plain) {
        tc.m.conv_ty(cx.depth as usize, wanted, its).then_some(())?;
        plain = Binds::default();
    }
    let mut deep = plain.clone();
    deep.in_a_type = true;
    let fits = !plain.unread || tc.read_on(cx, vars, (wanted, its), &mut deep).is_some();
    let deep = fits.then_some(deep);
    Some(Fit { given, plain, deep })
}

impl Choice {
    /// With `given` for argument `k`. What its type shows takes the place of what was chosen before.
    fn and(
        &self,
        tc: &mut Tc,
        (of, args): (&Unopened, &[Arg]),
        (k, given, value): (usize, usize, Val),
        shown: &Binds,
    ) -> Option<Choice> {
        let mut it = self.clone();
        for &(p, l) in &shown.levels {
            match it.levels.iter().find(|had| had.0 == p) {
                Some(had) => (had.1 == l).then_some(())?,
                None => it.levels.push((p, l)),
            }
        }
        for &(key, v) in &shown.terms {
            let v = bare_lambda(tc, v);
            it.values[argument_of(args, key)?] = Some(v);
        }
        it.values[k] = Some(value);
        it.by.push(given);
        let lemma = (&of.lemma, of.ty);
        it.waits = tc.looked_over(tc.cx, lemma, &of.levels, &it.values, &it.levels)?;
        Some(it)
    }
}

/// A premise may stay open although a given fits, if matching the conclusion already tells each variable and level of its type.
fn is_left_to_need(tc: &mut Tc, plain: &Copied, (k, var): (usize, Var), end: Val) -> bool {
    plain.premise(tc).get(k) == Some(&true) && {
        let [its, all] = [var.ty, end].map(|it| plain.shown_in(tc, it));
        its.terms.iter().all(|it| all.of(it.0).is_some())
            && (its.levels.iter()).all(|it| all.has_each_of(&[it.0]))
    }
}

fn copy(of: &Unopened, args: Vec<Arg>, chosen: Choice) -> Copied {
    let those = |waiting: bool| {
        let value = |k: usize| {
