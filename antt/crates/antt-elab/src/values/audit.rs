// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The audit of the calls that are shown. Nothing at print time checks that a stuck eliminator is the call that it is
//! shown as. In a build for tests each application that is read as a call is held against it: both are read back with everything unfolded, and must be one term.

use super::read::{Q, Reader, Unfolding};
use crate::elab::shown_calls::{Read, may_be_a_call, one_term_but_for_names};
use crate::session::SHOWN_CALLS_AUDITED;
use antt_terms::syntax::{DefId, Terms, Tm, TmId};
use antt_values::{Scope, Val};
use std::sync::atomic::Ordering::Relaxed;

/// Whether the cofibration is made of equations between dimensions, `∧`, `∨`, `⊤` and `⊥` alone.
fn is_of_dimensions_alone(ts: &Terms, face: TmId) -> bool {
    let mut todo = vec![face];
    while let Some(part) = todo.pop() {
        match ts.get(part) {
            Tm::CofEq(..) | Tm::CofTop | Tm::CofBot => {}
            Tm::CofAnd(a, b) | Tm::CofOr(a, b) => todo.extend([a, b]),
            _ => return false,
        }
    }
    true
}

type CallOf<'a> = &'a dyn Fn(TmId) -> Option<Read>;

impl Reader<'_, '_> {
    /// None: it cannot be held. An argument `λ ȳ. g` is made a term only where `ȳ` are the innermost of the binders that `g` stands beneath, in order.
    fn is_that_call(&mut self, (env, depth): (Scope, u32), t: TmId, read: &Read) -> Option<bool> {
        let (ts, anonymous) = (self.ts, self.ts.name("_"));
        let levels = Vec::from_iter(read.levels.iter().map(|l| ts.level(l.clone())));
        let mut applied = self.eval(env, ts.add(Tm::Def(read.shown, ts.level_args(&levels))));
        let variable = |r: &mut Self, level: u32| r.m.var(level as usize, Val::NONE);
        for arg in &read.args {
            let value = match arg {
                // (the eliminator never uses it: a variable, since a tuple pattern projects from it on the way)
                None => variable(self, depth),
                Some(arg) => {
                    let bound = arg.bound.len() as u32;
                    let mut levels = arg.bound.iter().zip(0..);
                    levels
                        .all(|(it, j)| it.0 + bound == arg.beneath + j)
                        .then_some(())?;
                    let more = Vec::from_iter(
                        (bound..arg.beneath).map(|k| variable(self, depth + k - bound)),
                    );
                    let deeper = self.m.push_all(env, more);
                    let lambda =
                        |b, it: &(_, Option<_>)| ts.add(Tm::Lam(it.1.unwrap_or(anonymous), b));
                    self.eval(deeper, arg.bound.iter().rfold(arg.body, lambda))
                }
            };
            applied = self.m.app(applied, value);
        }
        // (a call that is short of its last arguments is a λ where the eliminator is stuck)
        let (mut both, end) = ([self.eval(env, t), applied], depth + 1 + read.short as u32);
        for level in depth + 1..end {
            let x = variable(self, level);
            both = both.map(|f| self.m.app(f, x));
        }
        let [raw, applied] = both.map(|v| self.quote_in(Q::new(end), v, Unfolding::Everything));
        // (a λ's variable has no type here, so a path does not compute at an end)
        let mut at_an_end = false;
