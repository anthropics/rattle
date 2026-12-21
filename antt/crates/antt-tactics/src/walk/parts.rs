// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts of types, constructors, records and functions, each with its type, and the form written anew over them.
//! No form's visit is inlined into another's: the stack has to hold `NESTING` places, each with the frames of its own form alone.

use super::Ty;
use super::told::{Head, Step};
use super::visit::{Place, Role, Seeker, Walk};
use crate::calls::Shown;
use crate::{Res, Tc};
use antt_values::{Binder, ConId, FIELDS, Kind, Labels, Machine, Name, Node, Run, Tm, Val, View};

impl<S: Seeker> Walk<'_, S> {
    /// The form with what its parts have become; none if no part has changed.
    pub fn parts(&mut self, tc: &mut Tc, p: &Place, shown: &Shown) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let v = shown.v;
        if v.neutral() {
            return self.neutral(tc, p, shown);
        }
        match tc.m.view(v) {
            View::Pi(..) => self.function_type(tc, p, v),
            View::RecTy(labels, _) => self.record_type(tc, p, v, labels),
            View::Con(c, fields) => self.constructor(tc, p, (c, fields)),
            View::Rec(labels, fields) => self.record(tc, p, (labels, fields)),
            View::Data(..) | View::Record(..) | View::PathCon(..) => self.constant(tc, p, v),
            View::Lam(..) => self.function(tc, p, v),
            View::Function => match tc.m.kind(v) {
                Kind::DataPart | Kind::RecordPart | Kind::PathConPart => self.constant(tc, p, v),
                Kind::Cases | Kind::ElimPart => {
                    let whole = tc.m.elim_part(v, None);
                    self.constant(tc, p, whole)
                }
                _ => self.function(tc, p, v),
            },
            View::Ext(..) | View::ExtLam(_) | View::Sub(..) | View::InS(_) | View::Cube(_) => {
                self.of_the_cube(tc, p, v)
            }
            _ => Ok(None),
        }
    }

    /// The head form of the place's type, or `NONE`.
    pub fn former(tc: &mut Tc, p: &Place) -> Val {
        tc.m.force(p.ty.val())
    }

    /// Visits parts that stand side by side, first to last, and gives the terms of all if one has changed.
    /// `part` gives the step to a part and its type, which is not computed for a part that is passed by.
    fn in_a_row<'h>(
        &mut self,
        tc: &mut Tc<'_, 'h>,
        p: &Place,
        all: Run<'h>,
        part: &dyn Fn(&mut Tc<'_, 'h>, usize) -> (Step, Ty),
    ) -> Res<Option<Vec<Tm>>> {
        tc.m.meter.probe();
        let mut news = Vec::new();
        for k in 0..all.len() {
            if self.passes_by(tc, p.cx, all.get(k)) {
                continue;
            }
            let (step, ty) = part(tc, k);
            self.trail.push(step);
            let mut here = p.part(k, all.get(k), ty);
            if let (Role::Equivalence(left), 0) = (p.role, k) {
                here.role = Role::Map(left);
            }
            let new = self.enter(tc, &here)?;
            self.trail.pop();
            news.extend(new.map(|t| (k, t)));
        }
        Ok((!news.is_empty()).then(|| self.filled(tc, p, all, &news, part)))
    }

    /// The terms of all parts: those in `news`, and the others as they stand.
    #[inline(never)]
    fn filled<'h>(
        &mut self,
        tc: &mut Tc<'_, 'h>,
        p: &Place,
        all: Run<'h>,
        news: &[(usize, Tm)],
        part: &dyn Fn(&mut Tc<'_, 'h>, usize) -> (Step, Ty),
    ) -> Vec<Tm> {
        let mut news = news.iter().peekable();
        let one = |(k, v)| match news.next_if(|it| it.0 == k) {
            Some(it) => it.1,
            None => {
                let ty = part(tc, k).1;
                self.keep_place(tc, p.cx, v, ty)
            }
        };
        all.iter().enumerate().map(one).collect()
    }

    #[inline(never)]
    fn constructor<'h>(
        &mut self,
        tc: &mut Tc<'_, 'h>,
        p: &Place,
        (c, fields): (ConId, Run<'h>),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        if fields.is_empty() {
            return Ok(None);
        }
        let ty = Self::former(tc, p);
        let (typed, at) = (tc.builds(c, ty), tc.m.con_ref(c).at);
        let part = |tc: &mut Tc, k| {
            let of = typed.then(|| tc.m.entry_type(ty, at, k, |_, j| fields.get(j)));
            let step = Step::Argument(Head::Con(c), k as u32 + 1);
            (step, of.map_or(Ty::Unknown, Ty::Of))
        };
        let all = self.in_a_row(tc, p, fields, &part)?;
