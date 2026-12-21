// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The second reading, under binders. A variable that is applied to distinct bound variables has one solution
//! (Dale Miller's patterns, 1991).

use super::bundles::{Look, Misses};
use super::fit::{At, Fit, agree};
use super::{Binds, Costly, Frame, Key, Noted, Spine, Var, Vars};
use crate::tc::Tc;
use antt_values::{Binder, Cx, FIELDS, Node, Ren, Tag, Tm, Val, View};

/// What a second reading keeps.
pub(super) struct Under {
    /// the context of the match, in which all notes lie
    base: Cx,
    /// so many notes are the first reading's
    firm: usize,
    /// how many pairs of binders are around
    inside: u32,
    /// the variables that get no note from this reading
    pub spoiled: Vec<Key>,
    pub misfit: bool,
    /// the reading only tests: a variable that has no note fits nothing
    pub tests: bool,
    /// the positions of the values whose parts are being read, the outermost first
    positions: Vec<At>,
}

impl Under {
    fn new(base: Cx, firm: &Binds) -> Under {
        Under {
            base,
            firm: firm.terms.len(),
            inside: 0,
            spoiled: Vec::new(),
            misfit: false,
            tests: false,
            positions: Vec::new(),
        }
    }
}

/// What `read` adds to the notes of a first reading, and its answer outside the binders.
pub(super) fn beneath(
    tc: &mut Tc,
    cx: Cx,
    vars: Vars,
    firm: &Binds,
    read: impl FnOnce(&mut Fit, &mut Tc) -> bool,
) -> (Noted, bool) {
    let mut b = firm.clone();
    let mut fit = Fit::new(vars, &mut b, false, None);
    fit.under = Some(Under::new(cx, firm));
    let yes = read(&mut fit, tc);
    let mut under = fit.under.take().expect("a second reading");
    Fit::new(vars, &mut b, false, None).hold_to_their_types(tc, &mut under);
    let mut terms = b.terms.split_off(firm.terms.len());
    terms.retain(|it| !under.spoiled.contains(&it.0));
    let levels = b.levels.split_off(firm.levels.len());
    ((terms, levels, under.misfit), yes)
}

impl Fit<'_> {
    /// Each new note's type is held against its variable's by a first reading, which may settle more. A note of an impossible type is dropped.
    fn hold_to_their_types(mut self, tc: &mut Tc, under: &mut Under) {
        let (cx, mut k) = (under.base, under.firm);
        while let Some(&note @ (key, _)) = self.b.terms.get(k) {
            k += 1;
            let live = !under.spoiled.contains(&key);
            let Some(both) = live.then(|| self.types_of(tc, cx, note)).flatten() else {
                continue;
            };
            let mark = self.mark();
            self.b.missed = Misses::default();
            if self.fit(tc, cx, both, At::Unknown) {
                continue;
            }
            self.back_to(mark);
            let bundles =
                self.b.missed.asks_for_bundles() && tc.is_still_paid(Costly::UnderBinders);
            if !(bundles && self.whole(tc, cx, both, Look::default())) {
                self.back_to(mark);
                under.spoiled.push(key);
            }
        }
    }

    /// The first reading has noted it, so it fits anything.
    fn is_firm(&self, key: Key) -> bool {
        (self.under.as_ref()).is_some_and(|it| self.b.terms[..it.firm].iter().any(|it| it.0 == key))
    }

    /// `read` reads the parts of values at this position, which it may name by the number that it is handed.
    pub fn within(&mut self, at: At, read: impl FnOnce(&mut Self, Option<usize>) -> bool) -> bool {
        let told = !matches!(at, At::Unknown);
        let Some(under) = self.under.as_mut().filter(|_| told) else {
            return read(self, None);
        };
        let number = under.positions.len();
        under.positions.push(at);
        let yes = read(self, Some(number));
        (self.under.as_mut().expect("a second reading").positions).truncate(number);
        yes
    }

    /// The types of the two positions.
    fn types_at(&mut self, tc: &mut Tc, at: At) -> Option<(Val, Val)> {
        tc.m.meter.probe();
        let of_a_constant = |tc: &mut Tc, v, k| {
            let (ty, args) = tc.m.function(v);
            tc.m.along(ty, args.to(k), true).some()
        };
        let framed = |tc: &mut Tc, mut v, mut after: usize| loop {
            let own = match tc.m.view(v) {
                View::App(_, all) | View::Call(.., all) | View::Rigid(.., all) => all.len(),
                _ => 1,
            };
            match after.checked_sub(own) {
                Some(left) => (v, after) = (tc.m.below(v), left),
                None => return of_a_constant(tc, v, own - 1 - after),
            }
        };
        match at {
            At::Unknown => None,
            At::Part(whole, (p, t), k) => {
                let (ours, its) = self.types_at(tc, self.under.as_ref()?.positions[whole])?;
                Some((type_of_part(tc, p, ours, k)?, type_of_part(tc, t, its, k)?))
            }
            At::Body(p, t) => Some((tc.m.pi_cod(p.0, p.1), tc.m.pi_cod(t.0, t.1))),
            At::End(p, t, r) => {
                let r = tc.m.raw([r]);
                Some((tc.m.family(p, r), tc.m.family(t, r)))
            }
            At::Frame(p, t, after) => Some((framed(tc, p, after)?, framed(tc, t, after)?)),
            At::Argument(p, t, k) => Some((of_a_constant(tc, p, k)?, of_a_constant(tc, t, k)?)),
        }
    }

    /// A pair of binders gives all its notes or none. If an outermost pair does not fit, that is reported, and the other parts are still read.
    pub fn enter(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), at: At) -> bool {
        let mark = self.mark();
        let outermost = self.under.as_mut().is_some_and(|it| {
            it.inside += 1;
            it.inside == 1
        });
        let yes = self.inside(tc, cx, both, at);
        if !yes {
            self.back_to(mark);
        }
        if let Some(it) = &mut self.under {
            it.inside -= 1;
            it.misfit |= outermost && !yes;
        }
        yes || outermost
    }

    fn inside(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
        match (tc.m.view(p), tc.m.view(t)) {
            (View::Pi(..), _) => {
                let doms = (tc.m.pi_dom(p), tc.m.pi_dom(t));
                if !self.fit(tc, cx, doms, At::Unknown) {
                    return false;
                }
                let (inner, x, y) = self.bind(tc, cx, doms, false);
                let cods = (tc.m.pi_cod(p, x), tc.m.pi_cod(t, y));
                self.fit(tc, inner, cods, At::Unknown)
            }
            (View::RecTy(labels, ours), View::RecTy(its_labels, its)) => {
                let (mut cx, mut xs, mut ys) = (cx, Vec::new(), Vec::new());
                labels == its_labels
                    && ours.iter().zip(its).all(|(&a, &b)| {
                        let a = tc.m.eval_with(tc.m.scope_of(p), &xs, a);
                        let b = tc.m.eval_with(tc.m.scope_of(t), &ys, b);
                        let yes = self.fit(tc, cx, (a, b), At::Unknown);
                        if yes {
                            let (inner, x, y) = self.bind(tc, cx, (a, b), false);
                            cx = inner;
                            xs.push(x);
                            ys.push(y);
                        }
                        yes
                    })
            }
            (View::Lam(ours, _), its) if matches!(its, View::Lam(..)) || t.stuck() => {
                // (a stuck function is read as its expansion)
                let its = match its {
                    View::Lam(its, _) => its,
                    _ => Binder::Term,
                };
                let sort = match (ours, its) {
                    (Binder::Term, Binder::Term) => Val::NONE,
                    (Binder::Dim, Binder::Dim) => Val::INTERVAL,
                    (Binder::Cof, Binder::Cof) => Val::COF_SORT,
                    _ => return true,
                };
                let pis = (sort == Val::NONE).then(|| self.function_types(tc, cx, at));
                let (inner, x, y, at) = match pis.flatten() {
                    Some((ours, its, convert)) => {
                        let doms = (tc.m.pi_dom(ours), tc.m.pi_dom(its));
                        let (inner, x, y) = self.bind(tc, cx, doms, convert);
                        (inner, x, y, At::Body((ours, x), (its, y)))
                    }
                    None => {
                        self.kept.untyped += u64::from(sort == Val::NONE && !self.vars.sides);
                        let (inner, x) = tc.m.assume(cx, sort);
                        (inner, x, x, At::Unknown)
                    }
                };
                let bodies = (tc.m.app(p, x), tc.m.app(t, y));
                self.fit(tc, inner, bodies, at)
            }
            _ => true,
        }
    }

    /// The function types of two λs, if their positions tell them and their domains agree; and whether these convert as they stand.
    fn function_types(&mut self, tc: &mut Tc, cx: Cx, at: At) -> Option<(Val, Val, bool)> {
        let (ours, its) = self.types_at(tc, at)?;
        let [ours, its] = [ours, its].map(|it| tc.m.force(it));
        (ours.tag() == Tag::Pi && its.tag() == Tag::Pi).then_some(())?;
        let doms = (tc.m.pi_dom(ours), tc.m.pi_dom(its));
        let convert = tc.m.conv_ty(cx.depth as usize, doms.0, doms.1);
        let guesses = self.vars.may_guess && tc.matcher.guesses.on;
        (convert || guesses && self.types_fit(tc, cx, doms)).then_some((ours, its, convert))
    }

    /// One more variable. The context has it at the place's domain. The pattern has it at its own where the two may differ in what
    /// the variable computes to, as the ends of a path do.
    fn bind(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (ours, its): (Val, Val),
        convert: bool,
    ) -> (Cx, Val, Val) {
        let its = tc.m.open(its);
        let is_a_term = !matches!(
            tc.m.view(its),
            View::Interval | View::CofSort | View::ProofSort(_)
        );
        if self.vars.sides && is_a_term {
            let (inner, x) = tc.m.assume(cx, Val::NONE);
            return (inner, x, x);
        }
        let (inner, y) = tc.m.assume(cx, its);
        let form = tc.m.force(its);
        let shared = !is_a_term
            || form.tag() == Tag::Data
            || form.as_universe().is_some()
            || form.stuck()
            || convert
            || self.convert_at_the_notes(tc, cx, (ours, its));
        match shared {
            true => (inner, y, y),
            false => (inner, tc.m.var(cx.depth as usize, ours), y),
        }
    }

    /// Two types, the first with the notes put in.
    fn convert_at_the_notes(&mut self, tc: &mut Tc, cx: Cx, (ours, its): (Val, Val)) -> bool {
        ours == its
            || (self.at_the_notes(tc, cx, ours))
