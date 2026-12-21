// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What stands at a goal: the hypotheses, the terms at hand, and the rules that may fit.

use super::fit::Rule;
use super::proof::{By, Making, Proof};
use crate::added::*;
use crate::lemma::{Arg, Lemma, open_of};
use crate::matcher::{Binds, Costly, Frame, Heads, Last, Var, lasts_may_fit};
use crate::no::Res;
use crate::rules::{Fact, Rules};
use crate::tc::Tc;
use crate::written::How;
use antt_values::{Binder, Cx, Entry, Tag, Tm, Val, View};
use std::cell::OnceCell;
use std::ops::Range;
use std::rc::Rc;

/// The steps of one look at a fact that was made forward.
pub(super) const ONE_LOOK: u64 = 50_000;

#[derive(Clone, Copy)]
pub struct Hypothesis {
    pub var: Val,
    pub level: u32,
    pub ty: Val,
}

impl Hypothesis {
    pub(super) fn proof(&self) -> Proof {
        let (val, by) = (self.var, By::Variable(self.level));
        Proof { val, by }
    }
}

/// A search under way.
pub struct Seeker<'e, 'a, 'h> {
    pub tc: &'e mut Tc<'a, 'h>,
    pub rules: &'e mut Rules,
    /// where the present goal stands
    pub cx: Cx,
    /// in the order in which they were bound
    pub hypotheses: Vec<Hypothesis>,
    /// for the next fit alone: arguments that count where they have the type, and whose types tell levels
    pub proposed: Option<Vec<Option<Val>>>,
    /// the goal that was asked about last: how many arguments it takes, and what is left then
    beneath: (Val, usize, Val),
    pub(super) table: super::table::Table,
}

/// The type of a rule, with its arguments opened.
pub struct Laid {
    pub args: Vec<Arg>,
    pub open: Vec<Var>,
    pub end: Val,
    premise: OnceCell<Rc<[bool]>>,
    heads: OnceCell<Option<Heads>>,
}

/// The far end of a type: how many path types lie on the way through its arguments and families, and the former that is left.
/// `None`: an instance may have any. Declared types are numbered as `Tc::constant` numbers them.
#[derive(Clone, Copy, PartialEq)]
pub struct Ending(pub u32, pub Option<[u32; 3]>);

impl Ending {
    pub const RECORD: [u32; 3] = [4, 0, 0];
    pub const UNIVERSE: [u32; 3] = [5, 0, 0];
    const CONSTANT: u32 = 6;
    const VARIABLE: u32 = 7;
    const SHAPE: u32 = 8;

    /// False only if no instances of the two types end alike.
    pub fn may_agree(self, other: Ending) -> bool {
        let (fewer, more) = if self.0 <= other.0 {
            (self, other)
        } else {
            (other, self)
        };
        fewer.1.is_none() || fewer.0 == more.0 && more.1.is_none_or(|it| Some(it) == fewer.1)
    }
}

pub trait Formers {
    /// Variables below `depth` are fixed, so they count as formers.
    fn end_of(&mut self, ty: Val, depth: u32) -> Ending;
    /// False only if the formers show that the types do not convert: a look that spares the comparison.
    fn one_former(&mut self, a: Val, b: Val) -> bool;
}

/// What tells a type in head form from those with which it cannot convert. `None`: it may come to anything.
fn former(tc: &mut Tc, ty: Val, depth: u32) -> Option<[u32; 3]> {
    match tc.m.view(ty) {
        View::Data(d, sort, ..) => Some([0, d.0, sort]),
        View::Record(r, ..) => Some([2, r.0, 0]),
        View::RecTy(..) => Some(Ending::RECORD),
        View::Type(_) => Some(Ending::UNIVERSE),
        View::Pi(..) | View::Ext(..) => Some([Ending::SHAPE, tc.shape(ty).into(), 0]),
        _ if !ty.neutral() => None,
        _ => {
            let head = tc.head_of(ty);
            match tc.m.view(head) {
                View::Var(l) if l < depth => Some([Ending::VARIABLE, l, 0]),
                View::Rigid(d, ..) => Some([Ending::CONSTANT, d.0, 0]),
                _ => None,
            }
        }
    }
}

impl Formers for Tc<'_, '_> {
    fn end_of(&mut self, mut ty: Val, depth: u32) -> Ending {
        let mut paths = 0;
        loop {
            ty = self.open_some(ty, &[], usize::MAX).1;
            let pi = self.m.force(ty);
            if pi.tag() == Tag::Pi && self.m.pi_dom(pi) == Val::INTERVAL {
                let i = Val::dim(self.m.fresh(pi.flags()));
                ty = self.m.pi_cod(pi, i);
                continue;
            }
            let Some((.., family)) = self.ends(ty) else {
                break;
            };
            (ty, paths) = (family, paths + 1);
        }
        let ty = self.m.force(ty);
        // (what waits for a term or a dimension may come to anything at another instance)
        let waits = |it: &Frame| matches!(it, Frame::Elim(_) | Frame::ExtApp(_));
        let spine = ty.neutral().then(|| self.spine(ty)).flatten();
        if spine.is_some_and(|it| it.frames.iter().any(waits)) {
            return Ending(paths, None);
        }
        let shape = |it: &[u32; 3]| it[0] != Ending::SHAPE;
        Ending(paths, former(self, ty, depth).filter(shape))
    }

    fn one_former(&mut self, a: Val, b: Val) -> bool {
        let [a, b] = [a, b].map(|it| {
            let it = self.m.force(it);
            former(self, it, crate::tc::RIGID)
        });
        a.is_none() || b.is_none() || a == b
    }
}

/// The level of the variable that the lemma is, if the list names a hypothesis bare.
pub(super) fn bare(tc: &Tc, it: &Fact) -> Option<u32> {
    let Lemma::Term(t) = it.of.lemma else {
        return None;
    };
    let x = (tc.m.terms.var(t)).filter(|_| it.of.settled.iter().all(Option::is_none))?;
    Some(tc.cx.depth - 1 - x)
}

impl<'e, 'a, 'h> Seeker<'e, 'a, 'h> {
    /// The hypotheses are the call's, and then the variables by which `cx` extends its context.
    pub fn new(tc: &'e mut Tc<'a, 'h>, rules: &'e mut Rules, cx: Cx) -> Self {
        tc.needs_the_hypotheses();
        let since = (tc.cx.depth..cx.depth)
            .filter(|&l| matches!(tc.m.entry_at(cx, l), Entry::Var | Entry::Let));
        let levels = Vec::from_iter(tc.reach.iter().copied().chain(since));
        let typed = |level| {
            let (var, ty) = (tc.m.value_at(cx, level), tc.m.type_at(cx, level));
            (ty != Val::NONE && var != Val::DEAD).then_some(Hypothesis { var, level, ty })
        };
        Seeker {
            hypotheses: levels.into_iter().filter_map(typed).collect(),
            tc,
            rules,
            cx,
            proposed: None,
            beneath: (Val::NONE, 0, Val::NONE),
            table: Default::default(),
        }
    }

    pub fn converts(&mut self, a: Val, b: Val) -> bool {
        self.tc.m.conv_ty(self.cx.depth as usize, a, b)
    }

    /// For a match: nothing noted yet, and the search's settings.
    pub fn binds(&self) -> Binds {
        let mut it = Binds::default();
        it.by_normal_forms = self.rules.search.by_normal_forms;
        it.give_up_at = Some(self.rules.breaks_off_at());
        it
    }

    /// The type as a term, with calls folded and parts shared.
    pub fn written(&mut self, ty: Val) -> Tm {
        (self.rules.kept.written).of(self.tc, self.cx, (ty, Val::NONE), How::Folded)
    }

    /// Whether the search may go on. Past its share of steps it has broken off.
    pub(super) fn goes_on(&mut self) -> bool {
        if self.tc.steps() > self.rules.give_up_at {
            (self.rules.gave_up, self.rules.spent) = (true, true);
        }
        !self.rules.spent
    }

    /// How many of the givens are listed terms.
    pub(super) fn listed(&self) -> usize {
        (self.rules.search.listed).min(self.rules.has.givens.len())
    }

    /// [`Formers::one_former`] of an instance of the pattern. A native operation computes at numerals, and so do the cases that wait for it.
    pub(super) fn may_become(&mut self, pattern: Val, ty: Val) -> bool {
        let it = self.tc.m.force(pattern);
        let head = self.tc.m.is_eliminated(it).then(|| self.tc.head_of(it));
        head.is_some_and(|it| matches!(self.tc.m.view(it), View::Rigid(..)))
            || self.tc.one_former(pattern, ty)
    }

    /// Calls of one definition may convert with neither computed.
    fn called_alike(&mut self, a: Val, b: Val) -> bool {
        let [a, b] = [a, b].map(|it| self.tc.fold(it));
        let a = self.tc.called(a);
        a.is_some() && a == self.tc.called(b)
    }

    fn is_of_type(&mut self, ty: Val, goal: Val) -> bool {
        (!self.rules.search.may.strict || self.goes_on())
            && (self.called_alike(goal, ty) || self.tc.one_former(goal, ty))
            && self.converts(goal, ty)
