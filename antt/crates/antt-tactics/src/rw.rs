












                let [r, s] = onward(it);
                let path = settle::settled(tc, self, k)?;
                self.levels_have_closed(tc)?;
                steps.push(family::step(tc, self, k, &path)?);
                tc.closed(self.tactic, self.whole)?
                term = coerced(tc, None, [r, s, it.line, term]);
            .with("rewrites", told::rewrites(of_a_hypothesis))
            .with("tactic", Part::Word(tactic))
            .with("whole", Part::Val(tc.cx, ty))
            for it in &steps {
            if !self.list.has_filled(k) {
            let (f, line) = (tc.def(d, &[level]), tc.m.out().lam(i, Binder::Dim, line));
            let [s, r] = onward(it);
            let d = tc.m.def_id(prim.coerced);
            let line = tc.m.shifted(it.line, u32::from(rest.is_some()), 1);
            let stated = tc.m.quote(tc.cx, ty);
            let ty = Some(self.whole);
            None => {
            return Ok(Made { term, ty });
            Some(text) => tc.rest(text, Some(self.whole)),
            tc.app(f, &[r, s, line, t])
            tc.sort(tc.cx, stated).unwrap_or(Sort::Pre)
            term = coerced(tc, Some(it.level), [r, s, line, term]);
            }
            }
            }
        // (from the type before the step to the type after it)
        at_h: h.is_some(),
        by_a_last_try: false,
        for it in steps.iter().rev() {
        for k in 0..self.list.equations.len() {
        has_a_rest: !given.rests.is_empty(),
        if let Some(mut term) = h {
        inverse: back,
        it => it,
        let code = "tactic-rewrites-into-a-pretype";
        let ends = [tc.mk(Node::Zero), tc.mk(Node::One)];
        let fields = vec![("name", Part::Text(text)), ("definition", Part::Ref(d.0))];
        let mut steps = Vec::new();
        let mut term = match rest {
        let onward = |it: &Step| [ends[usize::from(it.right)], ends[usize::from(!it.right)]];
        let ty = self.m.force(ty);
        list: List::read(tc, &given, tactic)?,
        may_be_open: true,
        No::new(Kind::RewriteIntoPretype, Class::CallIllFormed, code, tc.at)
        None => tc.m.out().named(Node::Coe([r, s, line, t]), &[i]),
        Ok(Made::of(term))
        Part::Form("to-compute-with", fields)
        Some((level, prim)) => {
        Sort::Open(_) => {
        tactic,
        ty.as_universe().is_some() || self.undetermined(ty)
        whole: h.as_ref().map_or(tc.goal, |it| it.ty),
        }
        }
        }
        }
        }
        };
    /// `whole` has not been checked for blanks yet, or the last equation has put in something open
    /// a place was found by levels alone, or by the matcher's last try
    /// a term of the call's context under one dimension
    /// it is `L at h`
    /// it is `L t`
    /// it is `rw⁻¹`
    /// the goal, or the type of `h`, as the equations so far have left it
    /// the right side was rewritten, so the type before stands at 1
    /// Whether it is a universe or waits for a blank: no listed term is taken for an argument of such a type.
    at_h: bool,
    by_a_last_try: bool,
    fn made(&mut self, tc: &mut Tc, h: Option<Tm>, rest: Option<TmId>) -> Res<Made> {
    fn takes_no_given(&mut self, ty: Val) -> bool {
    fn takes_no_given(&mut self, ty: Val) -> bool;
    has_a_rest: bool,
    inverse: bool,
    let fields = vec![("sum", Part::Val(cx, sum)), ("other", Part::Val(cx, other))];
    let h = given.subjects.first().map(|it| tc.opened(it));
    let i = tc.m.name("i");
    let made = call.made(tc, h.map(|it| it.term), given.rests.first().copied());
    let mut call = Call {
    let sort = match tc.m.sort_of(tc.cx.depth, ty) {
    let tactic = if back { "rw⁻¹" } else { "rw" };
    level: Level,
    line: Tm,
    list: List,
    listed.map_or(Part::Absent, |(text, d)| {
    match level.zip(tc.looks.prim()) {
    may_be_open: bool,
    Part::Form("one-more-if", fields)
    right: bool,
    sort.level().map_err(|_| {
    tactic: &'static str,
    told::at_the_end(tc, &mut call, made)
    whole: Val,
    }
    }
    }
    })
    })
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `rw` and `rw⁻¹` (s4 §4.13): each equation of the list in turn carries the goal, or the type of a term, along a line of types.
/// A call, between two of its equations.
/// A coercion needs types of a universe: the level of `ty`, or the refusal of a pretype. `of_a_hypothesis`: for the words.
/// Advice for `n + 1` in `sum` against a successor in `other`; antt-elab looks whether they are there.
/// Advice for an author who may have listed a definition to have it computed.
/// prelude's definition, so that two copies are compared by their arguments; else, and while the prelude is checked, as a bare `coe`.
/// Runs `rw`, or `rw⁻¹` if `back`.
/// Tests of an argument's type.
/// The coercion of `t` from `r` to `s` along `line`, which binds a dimension. Given the level of the types, it is written as a call of the
/// What an equation has done.
impl Call {
impl Conditions for Tc<'_, '_> {
mod family;
mod givens;
mod head;
mod list;
mod path;
mod place;
mod settle;
mod told;
pub fn coerced(tc: &mut Tc, level: Option<Level>, [r, s, line, t]: [Tm; 4]) -> Tm {
pub fn kan_goal(tc: &mut Tc, tactic: &'static str, of_a_hypothesis: bool, ty: Val) -> Res<Level> {
pub fn one_more(cx: Cx, sum: Val, other: Val) -> Part {
pub fn rw(tc: &mut Tc, given: Given, back: bool) -> Res<Made> {
pub fn to_compute_with(listed: Option<(TmId, DefId)>) -> Part {
pub mod open;
pub trait Conditions {
struct Call {
struct Step {
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Binder, Cx, DefId, Level, Node, Sort, Tm, Val};
use crate::no::{Class, Part};
use crate::simp::Closes;
use crate::{Given, Made, No, Res, Tc};
use list::List;
}
}
}
}
}
}
}
}
}
}
