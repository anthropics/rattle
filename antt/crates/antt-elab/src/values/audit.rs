





                        (bound..arg.beneath).map(|k| variable(self, depth + k - bound)),
                        .all(|(it, j)| it.0 + bound == arg.beneath + j)
                        .then_some(())?;
                        |b, it: &(_, Option<_>)| ts.add(Tm::Lam(it.1.unwrap_or(anonymous), b));
                    );
                    let bound = arg.bound.len() as u32;
                    let deeper = self.m.push_all(env, more);
                    let lambda =
                    let more = Vec::from_iter(
                    let mut levels = arg.bound.iter().zip(0..);
                    levels
                    self.eval(deeper, arg.bound.iter().rfold(arg.body, lambda))
                "a stuck eliminator would be shown as a call of `{}` that does not compute to it",
                // (the eliminator never uses it: a variable, since a tuple pattern projects from it on the way)
                _ => Some(self.m.var(depth as usize, Val::NONE)),
                _ if under == 0 => None,
                continue;
                if (1..parts.len()).any(|k| matches!(ts.get(ts.arg(parts, k)), Tm::I0 | Tm::I1)));
                name(read.shown)
                None => variable(self, depth),
                one != Some(false),
                Some(arg) => {
                Tm::CofType => Some(Val::cof_var(depth)),
                Tm::IType => Some(Val::dim(depth)),
                }
            && let Some(read) = call(t)
            && may_be_a_call(ts, t)
            );
            .filter(|one| *one || !at_an_end)
            _ => None,
            _ => return false,
            _ => Tm::IType,
            applied = self.m.app(applied, value);
            assert!(
            at_an_end |= matches!(form, Tm::ExtApp(parts)
            both = both.map(|f| self.m.app(f, x));
            if face_of(k).is_some_and(|face| !is_of_dimensions_alone(ts, face)) {
            let env = self.m.push_all(env, x);
            let one = self.is_that_call(cx, t, &read);
            let value = match arg {
            let x = match bound {
            let x = variable(self, level);
            self.audit_shown_calls((env, depth + under), (call, name), part);
            SHOWN_CALLS_AUDITED[usize::from(one.is_none())].fetch_add(1, Relaxed);
            Tm::Box(_) if k >= 4 && !(k - 4).is_multiple_of(3) => Some(parts[k - (k - 4) % 3].0),
            Tm::CLam(..) => Tm::CofType,
            Tm::CofAnd(a, b) | Tm::CofOr(a, b) => todo.extend([a, b]),
            Tm::CofEq(..) | Tm::CofTop | Tm::CofBot => {}
            Tm::HCom(_) | Tm::Cap(_) if k >= 4 && k % 2 == 1 => Some(parts[k - 1].0),
            Tm::Lam(..) | Tm::LamP(..) => Tm::Prf,
            Tm::LamP(face, _) if k == 1 => Some(face),
            Tm::Pi(..) if let (1, Tm::PrfType(face)) = (k, bound) => Some(face),
            Tm::Pi(_, a, _) => ts.get(a),
            Tm::RecTy(_) | Tm::Let(..) => return,
            Tm::Sys(_) if k % 2 == 1 => Some(parts[k - 1].0),
            }
            };
            };
        &mut self,
        (call, name): (CallOf<'_>, &dyn Fn(DefId) -> String),
        // (a call that is short of its last arguments is a λ where the eliminator is stuck)
        // (a λ's variable has no type here, so a path does not compute at an end)
        cx @ (env, depth): (Scope, u32),
        for (k, &(part, under)) in parts.iter().enumerate() {
        for arg in &read.args {
        for level in depth + 1..end {
        if let Tm::App(..) | Tm::Proj(..) = form
        let (mut both, end) = ([self.eval(env, t), applied], depth + 1 + read.short as u32);
        let (ts, anonymous) = (self.ts, self.ts.name("_"));
        let [raw, applied] = both.map(|v| self.quote_in(Q::new(end), v, Unfolding::Everything));
        let bound = match form {
        let face_of = |k: usize| match form {
        let form = ts.get(t);
        let levels = Vec::from_iter(read.levels.iter().map(|l| ts.level(l.clone())));
        let mut applied = self.eval(env, ts.add(Tm::Def(read.shown, ts.level_args(&levels))));
        let mut at_an_end = false;
        let parts = ts.children_under(t);
        let ts = self.ts;
        let variable = |r: &mut Self, level: u32| r.m.var(level as usize, Val::NONE);
        match ts.get(part) {
        one_term_but_for_names(ts, self.g.limits().stack, raw, applied)
        self.m.deeper();
        t: TmId,
        ts.for_each_reachable(&[raw, applied], |_, form| {
        {
        }
        }
        }
        }
        }
        });
        };
        };
    ) {
    ///
    /// # Panics
    /// If a call does not compute to its eliminator.
    /// It goes through no record type, `let` or face that holds a cofibration variable.
    /// None: it cannot be held. An argument `λ ȳ. g` is made a term only where `ȳ` are the innermost of the binders that `g` stands beneath, in order.
    fn is_that_call(&mut self, (env, depth): (Scope, u32), t: TmId, read: &Read) -> Option<bool> {
    let mut todo = vec![face];
    pub(crate) fn audit_shown_calls(
    true
    while let Some(part) = todo.pop() {
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! shown as. In a build for tests each application that is read as a call is held against it: both are read back with everything unfolded, and must be one term.
//! The audit of the calls that are shown. Nothing at print time checks that a stuck eliminator is the call that it is
/// Whether the cofibration is made of equations between dimensions, `∧`, `∨`, `⊤` and `⊥` alone.
fn is_of_dimensions_alone(ts: &Terms, face: TmId) -> bool {
impl Reader<'_, '_> {
type CallOf<'a> = &'a dyn Fn(TmId) -> Option<Read>;
use antt_terms::syntax::{DefId, Terms, Tm, TmId};
use antt_values::{Scope, Val};
use crate::elab::shown_calls::{Read, may_be_a_call, one_term_but_for_names};
use crate::session::SHOWN_CALLS_AUDITED;
use std::sync::atomic::Ordering::Relaxed;
use super::read::{Q, Reader, Unfolding};
}
}
