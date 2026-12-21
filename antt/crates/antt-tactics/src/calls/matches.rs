// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function's own match waits. The function is run on variables, and again at each constructor that its match meets.
//! What that leaves is kept, and serves all calls of the function with as many arguments.

use super::{Made, Reading};
use crate::Tc;
use crate::matcher::Frame;
use antt_values::{ConId, DefId, Kind, Lenv, Map, Name, Tag, Val, View};
use std::ops::Range;

/// What is left of a function that is run on variables, with constructors put for those that its match has taken apart so far.
struct Left {
    /// the levels of the variables that are new here: arguments, or fields
    new: Range<u32>,
    /// what is taken apart next: a variable's level, and a path of fields in it; none, if what is left is no match of the function's own
    on: Option<(u32, Vec<Name>)>,
    /// the eliminator, and the frames over it; empty, if a projection or a path application is what waits
    frames: Vec<Val>,
    met: Met,
    /// what is left at each constructor, by its index in [`Matches::all`]
    next: Map<ConId, usize>,
    /// compiled code was run on the way
    compiled: bool,
}

/// The eliminators of the function's match that were met so far.
#[derive(Clone, Default)]
struct Met {
    /// their cases, as [`Tc::text_of_cases`] gives them
    cases: Vec<Val>,
    /// one of them takes a field apart
    a_field: bool,
    /// what they took apart, each with the constructor that was put for it
    patterns: Vec<(Val, Val)>,
    /// the function recurses through a memo
    memo: bool,
}

#[derive(Default)]
pub(super) struct Matches {
    /// by definition, levels and number of arguments: the index in `all` of what is left at variables
    first: Map<(DefId, Lenv, usize), usize>,
    all: Vec<Left>,
    /// a blank stands in something that is left
    open: bool,
}

impl Matches {
    /// A blank has been solved.
    pub fn forgets(&mut self) {
        if std::mem::take(&mut self.open) {
            self.first.clear();
        }
    }
}

impl Tc<'_, '_> {
    /// The call's entry in [`Matches::first`].
    fn left_of(&mut self, call: Val) -> usize {
        let parts = self.m.parts(call);
        let key = (
            self.def_called(call),
            Lenv::of(parts.get(0)),
            parts.len() - 1,
        );
        let first = self.ways.matches.first.get(&key).copied();
        first.unwrap_or_else(|| self.at_variables(key))
    }

    /// If the call's own match waits on an argument, on a part or a field of one, or lacks it: the number of calls on the way of what it waits on.
    pub(super) fn waits(&mut self, call: Val, how: Reading) -> Option<u64> {
        self.m.meter.probe();
        let (first, on) = (self.left_of(call), self.waited_on(call)?);
        if self.ways.matches.all[first].compiled {
            // (the compiled code is run, so that its cases get their names)
            let computed = false;
            self.calls_on_the_way(call, Reading { computed, ..how });
        }
        Some(self.calls_on_the_way(on, how))
    }

    /// The cases of the function's first match, as [`Tc::text_of_cases`] gives them. None: it has none at variables, or recurses through a memo.
    pub(crate) fn first_match(&mut self, call: Val) -> Option<Val> {
        let at = self.left_of(call);
        let left = &self.ways.matches.all[at];
        (left.met.cases.first().copied()).filter(|_| !left.met.memo && left.on.is_some())
    }

    /// A key for the cases of an eliminator, the same for all closures of one text.
    pub(crate) fn text_of_cases(&mut self, cases: Val) -> Val {
        let cases = self.m.open(cases);
        let cases = self.m.cases_as_written(cases);
        match self.m.kind(cases) {
            Kind::Cases => Val::nat(self.m.text_in(cases).0.into()),
            _ => cases,
        }
    }

    /// What the call's own match waits on, if it waits; `Val::NONE` if the call lacks that argument.
    fn waited_on(&mut self, call: Val) -> Option<Val> {
        let (mut at, args) = (self.left_of(call), self.m.parts(call).from(1));
        let mut given = Vec::from_iter(self.ways.matches.all[at].new.clone().zip(args.iter()));
        loop {
            let left = &self.ways.matches.all[at];
            let (x, mut fields) = left.on.clone()?;
            // (a projection waits on the record itself)
            fields.retain(|_| !left.frames.is_empty());
            let Some(&(_, mut on)) = given.iter().find(|it| it.0 == x) else {
                return Some(Val::NONE);
            };
            for label in fields {
                let record = self.m.force(on);
                on = self.m.proj(record, label);
            }
            let form = self.m.force(on);
            let Some((c, parts)) = self.m.as_con(form) else {
                return form.neutral().then_some(on);
            };
            let next = self.ways.matches.all[at].next.get(&c).copied();
            at = next.unwrap_or_else(|| self.at_a_constructor(at, c, parts.len()));
            given.extend(self.ways.matches.all[at].new.clone().zip(parts.iter()));
        }
    }

    /// A variable of this type; none, if it is a sort of proofs.
    fn any_of(&mut self, ty: Val) -> Option<Val> {
        let ty = self.m.open(ty);
        let (level, x) = self.rigid(ty);
        match self.m.view(ty) {
            View::ProofSort(_) => None,
            View::Interval | View::CofSort => Some(self.m.variable(level, ty).1),
            _ => Some(x),
        }
    }

    /// The same for the domain of `ty`, which becomes the codomain there. If `ty` is no Π, the variable has no type.
    fn any_argument(&mut self, ty: &mut Val) -> Option<Val> {
        let pi = Some(self.m.force(*ty)).filter(|it| it.tag() == Tag::Pi);
        let dom = pi.map_or(Val::NONE, |pi| self.m.pi_dom(pi));
        let x = self.any_of(dom)?;
        *ty = pi.map_or(Val::NONE, |pi| self.m.pi_cod(pi, x));
        Some(x)
    }

    /// A function that takes a proof of a face, given or still to come, is not run, and has no match of its own.
    fn at_variables(&mut self, key: (DefId, Lenv, usize)) -> usize {
        let (from, mut ty) = (self.next_rigid(), self.m.def_type(key.0, key.1));
        let args = (0..key.2).map(|_| self.any_argument(&mut ty));
        let mut args = args.collect::<Option<Vec<Val>>>();
        let (new, mut rest) = (from..self.next_rigid(), ty);
        while args.is_some() && self.m.force(rest).tag() == Tag::Pi {
            args = args.filter(|_| self.any_argument(&mut rest).is_some());
        }
        let left = args.map(|args| self.m.call_value(key.0, key.1, &args));
