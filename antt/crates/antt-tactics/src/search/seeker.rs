






































                && (!whole || brackets && self.tc.is_still_paid(Costly::AtInstances))
                && bare(self.tc, it).is_some_and(|l| self.hypotheses.iter().any(|h| h.level == l));
                _ => None,
                break;
                continue;
                continue;
                continue;
                continue;
                continue;
                heads.get_or_insert_with(|| sifts.then(|| seeker.tc.heads_within(None, end))?);
                let i = Val::dim(self.m.fresh(pi.flags()));
                let premise = laid.premise.get_or_init(read).clone();
                let premises = self.premises_of(it).iter().filter(|it| **it).count();
                let read = || self.tc.premises(self.cx, ty, &[]).into();
                listed.push((premises, n));
                return None;
                return Some((k, it));
                return Some(it.proof());
                rules.push(Rule::Hypothesis(level, ty, premise));
                ty = self.m.pi_cod(pi, i);
                View::Rigid(d, ..) => Some([Ending::CONSTANT, d.0, 0]),
                View::Var(l) if l < depth => Some([Ending::VARIABLE, l, 0]),
            && (self.called_alike(goal, ty) || self.tc.one_former(goal, ty))
            && self.converts(goal, ty)
            (goal.as_ref()).is_none_or(|it| seeker.may_fit(rule, it, takes == 0, brackets))
            (other, self)
            (self, other)
            (self.rules.gave_up, self.rules.spent) = (true, true);
            (ty != Val::NONE && var != Val::DEAD).then_some(Hypothesis { var, level, ty })
            (ty, paths) = (family, paths + 1);
            .filter(|&l| matches!(tc.m.entry_at(cx, l), Entry::Var | Entry::Let));
            args,
            beneath: (Val::NONE, 0, Val::NONE),
            cx,
            end,
            former(self, it, crate::tc::RIGID)
            heads: OnceCell::new(),
            hypotheses: levels.into_iter().filter_map(typed).collect(),
            if !self.rules.search.searches && !self.may_become(it.proves, end) {
            if k >= listed && !self.goes_on() {
            if laid.args.len() <= takes {
            if let Some(it) = self.looks_at(k, fits) {
            if may_fit(self, its.as_ref(), false) {
            if may_fit(self, its.flatten(), it.of.in_brackets.contains(&true)) {
            if once || it.of.args.len() < takes {
            if pi.tag() == Tag::Pi && self.m.pi_dom(pi) == Val::INTERVAL {
            if self.is_of_type(it.ty, goal) {
            if self.tc.m.force(ty).tag() != Tag::Pi {
            let (args, end) = self.tc.open_some(goal, &[], usize::MAX);
            let (val, ty) = (self.rules.has.givens[k].val, self.rules.has.givens[k].ty);
            let (var, ty) = (tc.m.value_at(cx, level), tc.m.type_at(cx, level));
            let by = self.rules.search.origin(By::Given(k));
            let fits = |seeker: &mut Self| seeker.is_of_type(ty, goal).then_some(Proof { val, by });
            let goal =
            let head = tc.head_of(ty);
            let Hypothesis { level, ty, .. } = self.hypotheses[k];
            let it = self.hypotheses[k];
            let it = self.m.force(it);
            let its = laid.heads.get_or_init(read);
            let its = self.rules.search.searches.then(|| it.heads(self.tc));
            let laid = self.laid_out(ty);
            let once = !self.rules.search.keeps_the_listed
            let pi = self.m.force(ty);
            let read = || sifts.then(|| self.tc.heads_within(Some(&laid.open), laid.end))?;
            let sifts = seeker.rules.search.searches;
            let sifts = self.rules.search.searches;
            let Some((.., family)) = self.ends(ty) else {
            m.quote_at(inner, inside.val, cod),
            m.terms.binder(m.text_in(pi)),
            match tc.m.view(head) {
            open: open_of(&args),
            premise: OnceCell::new(),
            proposed: None,
            return Ending(paths, None);
            return found;
            return it.clone();
            return look(self);
            return None;
            return Proof::plain(val);
            rules,
            self.beneath = (goal, args.len(), end);
            self.tc.m.type_at(inner, level),
            self.tc.m.value_at(inner, level),
            table: Default::default(),
            tc,
            ty = self.open_some(ty, &[], usize::MAX).1;
            || lasts_may_fit(rule.last, goal.last)
            || rule.last == Last::UnderAProjection
            || rule.may_fit_late(self.tc, goal) && self.rules.reads_late()
            || self.tc.one_former(pattern, ty)
            || stuck && (!whole || self.rules.search.by_normal_forms)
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
            }
            };
        !self.rules.spent
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!self.rules.search.may.strict || self.goes_on())
        (0..all).map(|k| outside.get(k) == Some(&true)).collect()
        (pi, cod): (Val, Val),
        (self.beneath.1, self.beneath.2)
        (self.cx, self.tc.met_a_bound) = (cx, met);
        (self.rules.kept.written).of(self.tc, self.cx, (ty, Val::NONE), How::Folded)
        (self.rules.search.laid_out).extend(lasts.then(|| (ty, it.clone())));
        (self.rules.search.listed).min(self.rules.has.givens.len())
        (self.tc).spend((facts.len() + self.hypotheses.len()) as u64 / 8);
        );
        );
        *first = first.or(seen.is_none().then_some(lemma));
        // (what waits for a term or a dimension may come to anything at another instance)
        _ => {
        _ if !ty.neutral() => None,
        a.is_none() || b.is_none() || a == b
        a.is_some() && a == self.tc.called(b)
        Ending(paths, former(self, ty, depth).filter(shape))
        fewer.1.is_none() || fewer.0 == more.0 && more.1.is_none_or(|it| Some(it) == fewer.1)
        for (n, it) in facts.iter().enumerate() {
        for k in (0..self.hypotheses.len()).rev() {
        for k in (0..self.hypotheses.len()).rev() {
        for k in among {
        head.is_some_and(|it| matches!(self.tc.m.view(it), View::Rigid(..)))
        if found.is_some() {
        if it.searches && !it.own {
        if let Some(it) = self.rules.search.laid_out.get(&ty).filter(|_| lasts) {
        if self.beneath.0 != goal {
        if self.rules.search.beside[at].left_out.get() {
        if self.tc.steps() > self.rules.give_up_at {
        if spine.is_some_and(|it| it.frames.iter().any(waits)) {
        inner: impl FnOnce(&mut Self, Val) -> Res<Option<Val>>,
        inside: Option<Proof>,
        it
        it
        it.by_normal_forms = self.rules.search.by_normal_forms;
        it.give_up_at = Some(self.rules.breaks_off_at());
        it.keep(val, making)
        k: usize,
        lemma: usize,
        let (args, end) = self.tc.open_some(ty, &[], usize::MAX);
        let (body, name) = (
        let (cx, met) = (self.cx, self.tc.met_a_bound);
        let (facts, mut listed) = (self.rules.has.facts.clone(), Vec::new());
        let (fewer, more) = if self.0 <= other.0 {
        let (inside, m) = (inside?, &mut *self.tc.m);
        let (mut heads, mut rules) = (None, Vec::new());
        let (outer, dom) = (self.cx, self.tc.m.pi_dom(pi));
        let (takes, end) = self.beneath(goal);
        let (under, x) = self.tc.m.assume(outer, dom);
        let (val, by) = (self.var, By::Variable(self.level));
        let (var, ty) = (
        let [a, b] = [a, b].map(|it| self.tc.fold(it));
        let [a, b] = [a, b].map(|it| {
        let a = self.tc.called(a);
        let all = it.of.args.len().max(outside.len());
        let beside = |at: usize| Some((at, self.rules.search.beside[at].made_by?));
        let cod = self.tc.m.pi_cod(pi, x);
        let first = &mut self.rules.search.left_out;
        let found = (self.listed_term(goal)).or_else(|| self.constant_path(goal));
        let function = m.out().lam(name, Binder::Term, body);
        let head = self.tc.m.is_eliminated(it).then(|| self.tc.head_of(it));
        let inner = std::mem::replace(&mut self.cx, outer);
        let inside = inner(self, cod)?.map(Proof::plain);
        let it = &mut self.rules.search;
        let it = Rc::new(Laid {
        let it = self.tc.m.force(pattern);
        let lasts = !self.rules.under_a_face;
        let level = inner.depth - 1;
        let levels = Vec::from_iter(tc.reach.iter().copied().chain(since));
        let listed = self.listed();
        let mut it = Binds::default();
        let mut may_fit = |seeker: &mut Self, rule: Option<&Heads>, brackets| {
        let mut paths = 0;
        let outside = it.of.premise(self.tc);
        let path = self.tc.refl(self.cx, goal)?;
        let seen = crate::tc::within(self, |seeker| seeker.tc, ONE_LOOK, look);
        let seen = self.one_look(lemma, look);
        let shape = |it: &[u32; 3]| it[0] != Ending::SHAPE;
        let since = (tc.cx.depth..cx.depth)
        let Some((at, lemma)) = k.checked_sub(self.listed()).and_then(beside) else {
        let Some(rule) = rule else { return true };
        let spine = ty.neutral().then(|| self.spine(ty)).flatten();
        let stuck = matches!(rule.last, Last::NoPattern | Last::Eliminated);
        let ty = self.m.force(ty);
        let typed = |level| {
        let val = m.eval_in(outer.env, function);
        let waits = |it: &Frame| matches!(it, Frame::Elim(_) | Frame::ExtApp(_));
        listed.sort();
        look: impl FnOnce(&mut Self) -> Option<T>,
        look: impl FnOnce(&mut Self) -> T,
        loop {
        None
        None
        Ok(self.comes_out(outer, (pi, cod), inside).map(|it| it.val))
        outer: Cx,
        pi: Val,
        Proof { val, by }
        return None;
        rule.defs.iter().any(|d| goal.defs.contains(d))
        rules
        rules.extend(listed.into_iter().map(|it| Rule::Fact(it.1)));
        Seeker {
        seen
        seen?
        self.cx = inner;
        self.goes_under(under);
        self.hypotheses.pop();
        self.hypotheses.push(Hypothesis { var, level, ty });
        self.rules.search.beside[at].left_out.set(seen.is_none());
        self.tc.m.conv_ty(self.cx.depth as usize, a, b)
        self.tc.m.holds_beside(size_of::<Making>());
        Some(Proof::plain(self.tc.m.eval_in(self.cx.env, path)))
        Some(self.given(0..self.listed(), goal)?.1)
        Some(self.keep(val, Making::Under(inner, name, inside, cod)))
        tc.needs_the_hypotheses();
        View::Data(d, sort, ..) => Some([0, d.0, sort]),
        View::Pi(..) | View::Ext(..) => Some([Ending::SHAPE, tc.shape(ty).into(), 0]),
        View::Record(r, ..) => Some([2, r.0, 0]),
        View::RecTy(..) => Some(Ending::RECORD),
        View::Type(_) => Some(Ending::UNIVERSE),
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
        }
        }
        }
        }
        } else {
        });
        });
        };
        };
        };
        };
    ) -> Option<Proof> {
    ) -> Option<T> {
    ) -> Option<T> {
    ) -> Res<Option<Val>> {
    /// [`Formers::one_former`] of an instance of the pattern. A native operation computes at numerals, and so do the cases that wait for it.
    /// `inner` at what the function type comes to under its binder; its proof as a function.
    /// A listed term of the type.
    /// A listed term, the constant path or a hypothesis.
    /// A look at a given. One at a made fact is bounded: past that the fact is left out for good.
    /// A look at what the lemma of this entry yields, if it takes no more than [`ONE_LOOK`].
    /// Back to `outer`, with the proof of `cod` as a function.
    /// Calls of one definition may convert with neither computed.
    /// False only if no instances of the two types end alike.
    /// False only if the formers show that the types do not convert: a look that spares the comparison.
    /// For a match: nothing noted yet, and the search's settings.
    /// for the next fit alone: arguments that count where they have the type, and whose types tell levels
    /// Goes on in the context `inner`, whose last variable becomes a hypothesis.
    /// How many arguments the goal takes, and what it ends in.
    /// How many of the givens are listed terms.
    /// Hypotheses and lemmas by rank, but for those that are seen not to fit. A side condition passes none over by heads.
    /// in the order in which they were bound
    /// Of each argument of the fact, whether it is a premise. Under a face that goes by its type outside.
    /// Only `search` and the side conditions ask what a proof has used.
    /// The first of these givens that has the type.
    /// the goal that was asked about last: how many arguments it takes, and what is left then
    /// The hypotheses are the call's, and then the variables by which `cx` extends its context.
    /// The type as a term, with calls folded and parts shared.
    /// Variables below `depth` are fixed, so they count as formers.
    /// where the present goal stands
    /// Whether a rule that ends so may fit a goal that ends so. `whole`: the goal takes no argument, so the two are matched.
    /// Whether the search may go on. Past its share of steps it has broken off.
    beneath: (Val, usize, Val),
    const CONSTANT: u32 = 6;
    const SHAPE: u32 = 8;
    const VARIABLE: u32 = 7;
    fn called_alike(&mut self, a: Val, b: Val) -> bool {
    fn end_of(&mut self, mut ty: Val, depth: u32) -> Ending {
    fn end_of(&mut self, ty: Val, depth: u32) -> Ending;
    fn is_of_type(&mut self, ty: Val, goal: Val) -> bool {
    fn may_fit(&mut self, rule: Option<&Heads>, goal: &Heads, whole: bool, brackets: bool) -> bool {
    fn one_former(&mut self, a: Val, b: Val) -> bool {
    fn one_former(&mut self, a: Val, b: Val) -> bool;
    heads: OnceCell<Option<Heads>>,
    let Lemma::Term(t) = it.of.lemma else {
    let x = (tc.m.terms.var(t)).filter(|_| it.of.settled.iter().all(Option::is_none))?;
    match tc.m.view(ty) {
    premise: OnceCell<Rc<[bool]>>,
    pub args: Vec<Arg>,
    pub const RECORD: [u32; 3] = [4, 0, 0];
    pub const UNIVERSE: [u32; 3] = [5, 0, 0];
    pub cx: Cx,
    pub end: Val,
    pub fn binds(&self) -> Binds {
    pub fn closes(&mut self, goal: Val) -> Option<Proof> {
    pub fn converts(&mut self, a: Val, b: Val) -> bool {
    pub fn enters(
    pub fn may_agree(self, other: Ending) -> bool {
    pub fn new(tc: &'e mut Tc<'a, 'h>, rules: &'e mut Rules, cx: Cx) -> Self {
    pub fn rules_for(&mut self, goal: Val) -> Vec<Rule> {
    pub fn written(&mut self, ty: Val) -> Tm {
    pub hypotheses: Vec<Hypothesis>,
    pub level: u32,
    pub open: Vec<Var>,
    pub proposed: Option<Vec<Option<Val>>>,
    pub rules: &'e mut Rules,
    pub tc: &'e mut Tc<'a, 'h>,
    pub ty: Val,
    pub var: Val,
    pub(super) fn beneath(&mut self, goal: Val) -> (usize, Val) {
    pub(super) fn comes_out(
    pub(super) fn constant_path(&mut self, goal: Val) -> Option<Proof> {
    pub(super) fn given(&mut self, among: Range<usize>, goal: Val) -> Option<(usize, Proof)> {
    pub(super) fn goes_on(&mut self) -> bool {
    pub(super) fn goes_under(&mut self, inner: Cx) {
    pub(super) fn keep(&mut self, val: Val, making: Making) -> Proof {
    pub(super) fn laid_out(&mut self, ty: Val) -> Rc<Laid> {
    pub(super) fn listed(&self) -> usize {
    pub(super) fn listed_term(&mut self, goal: Val) -> Option<Proof> {
    pub(super) fn looks_at<T>(
    pub(super) fn may_become(&mut self, pattern: Val, ty: Val) -> bool {
    pub(super) fn one_look<T>(
    pub(super) fn premises_of(&mut self, it: &Fact) -> Rc<[bool]> {
    pub(super) fn proof(&self) -> Proof {
    pub(super) table: super::table::Table,
    Some(tc.cx.depth - 1 - x)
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What stands at a goal: the hypotheses, the terms at hand, and the rules that may fit.
/// `None`: an instance may have any. Declared types are numbered as `Tc::constant` numbers them.
/// A search under way.
/// The far end of a type: how many path types lie on the way through its arguments and families, and the former that is left.
/// The level of the variable that the lemma is, if the list names a hypothesis bare.
/// The steps of one look at a fact that was made forward.
/// The type of a rule, with its arguments opened.
/// What tells a type in head form from those with which it cannot convert. `None`: it may come to anything.
fn former(tc: &mut Tc, ty: Val, depth: u32) -> Option<[u32; 3]> {
impl Ending {
impl Formers for Tc<'_, '_> {
impl Hypothesis {
impl<'e, 'a, 'h> Seeker<'e, 'a, 'h> {
pub struct Ending(pub u32, pub Option<[u32; 3]>);
pub struct Hypothesis {
pub struct Laid {
pub struct Seeker<'e, 'a, 'h> {
pub trait Formers {
pub(super) const ONE_LOOK: u64 = 50_000;
pub(super) fn bare(tc: &Tc, it: &Fact) -> Option<u32> {
use antt_values::{Binder, Cx, Entry, Tag, Tm, Val, View};
use crate::added::*;
use crate::lemma::{Arg, Lemma, open_of};
use crate::matcher::{Binds, Costly, Frame, Heads, Last, Var, lasts_may_fit};
use crate::no::Res;
use crate::rules::{Fact, Rules};
use crate::tc::Tc;
use crate::written::How;
use std::cell::OnceCell;
use std::ops::Range;
use std::rc::Rc;
use super::fit::Rule;
use super::proof::{By, Making, Proof};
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
