// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Congruences, `(X ↔ Y) → (F X ↔ F Y)`: they carry a function through a former that is no function type or product.

use super::Converses;
use super::carry::{Part, Step, pair, tuple};
use super::round::Walk;
use crate::lemma::{Arg, argument_of};
use crate::matcher::{Binds, Last};
use crate::no::Res;
use crate::rules::{Equation, Gives};
use crate::simp::apply::{Applies, Instance, Place, Why};
use crate::tc::Tc;
use crate::walk::Way;
use antt_values::{Binder, Cx, Tm, Val};

/// The premises that lead inside.
pub struct Congruence(Vec<Premise>);

/// A premise `X ↔ Y` between two arguments, of which the side that is found shows just `X`. The numbers count among the arguments.
#[derive(Clone, Copy)]
struct Premise {
    at: usize,
    shown: usize,
    other: usize,
    /// it is `Y ↔ X`
    turned: bool,
}

pub fn of<'e>(tc: &mut Tc, it: &'e Equation) -> Option<&'e Congruence> {
    let look = || {
        // (a side that computes to its variable would lead to the place again)
        (it.gives == Gives::Iff && it.of.open.len() > 2 && it.heads.last != Last::Any)
            .then_some(())?;
        let (args, mut shows) = (&it.of.args, None);
        let mut premise = |(at, arg): (usize, &Arg)| {
            let (a, b) = tc.converse(tc.cx, arg.open()?.ty)?;
            let [a, b] = [a, b].map(|side| {
                let side = tc.fold(side);
                tc.key_of(side)
            });
            let shows = shows.get_or_insert_with(|| it.of.shown_in(tc, it.from));
            let turned = shows.of(b?).is_some();
            let [a, b] = [argument_of(args, a?)?, argument_of(args, b?)?];
            let [shown, other] = if turned { [b, a] } else { [a, b] };
            let is_shown = |j: usize| args[j].open().is_some_and(|it| shows.of(it.key).is_some());
            (is_shown(shown) && !is_shown(other)).then_some(Premise {
                at,
                shown,
                other,
                turned,
            })
        };
        let all = Vec::from_iter(args.iter().enumerate().filter_map(&mut premise));
        (!all.is_empty()).then_some(Congruence(all))
    };
    it.known.congruence.get_or_init(look).as_ref()
}

/// By the first congruence among these equations beneath which something changes, and which is typed at what that leaves.
pub fn through(walk: &mut Walk, tc: &mut Tc, all: &[usize], at: &Place, way: Way) -> Res<Part> {
    let equations = walk.rules.has.equations.clone();
    for &n in all {
        let it = &equations[n];
        let Some(leads) = of(tc, it) else {
            continue;
        };
        let Some(noted) = walk.rules.fit(tc, n, at) else {
            continue;
        };
        let Some(shown) = shown(tc, it, leads, at, &noted) else {
            continue;
        };
        let mut parts = Vec::with_capacity(shown.len());
        for (&x, premise) in shown.iter().zip(&leads.0) {
            parts.push(walk.place(tc, at.cx, x, way.further(premise.at as u32))?);
        }
        if parts.iter().all(Option::is_none) {
            continue;
        }
        let beneath = Vec::from_iter(leads.0.iter().copied().zip(shown).zip(parts));
        match applied(tc, (it, noted), at, &walk.steps, &beneath) {
            Ok(by) => {
                let left = tc.m.quote(at.cx, by.to);
                let beneath = beneath.iter().filter_map(|it| it.1).collect();
                return Ok(Some(walk.made(n, at, way, (by, left), beneath)));
            }
            Err(Some(why)) => walk.rules.told.not_applied(n, why),
            Err(None) => {}
        }
    }
    Ok(None)
}

/// What the place shows for the premises' sides, if these are types.
fn shown(
    tc: &mut Tc,
    it: &Equation,
