










                    let whole = tc.m.elim_part(v, None);
                    self.constant(tc, p, whole)
                _ => self.function(tc, p, v),
                continue;
                here,
                here.role = Role::Map(left);
                Kind::Cases | Kind::ElimPart => {
                Kind::DataPart | Kind::RecordPart | Kind::PathConPart => self.constant(tc, p, v),
                let face = tc.m.atomic_in(tc.m.scope_of(f), face);
                let ty = part(tc, k).1;
                return self.body_under_a_hypothesis(tc, p, (f, ty), (dom, face));
                self.keep_place(tc, p.cx, v, ty)
                self.of_the_cube(tc, p, v)
                self.part(tc, Step::Field("type of field", label), &here)?,
                tc.m.mk(Kind::ProofSort, 0, [face])
                }
            && tc.m.labels(ty) == labels;
            &p.part(0, body, cod).within(cx),
            (cx, x) = self.bind(tc, cx, label, ty);
            (cx, x) = tc.m.assume_so(p.cx, left, false);
            (step, of.map_or(Ty::Unknown, Ty::Of))
            (step, of.map_or(Ty::Unknown, Ty::Of))
            ));
            _ => Binder::Term,
            _ => None,
            _ => Ok(None),
            _ => self.part(tc, Step::Word("domain"), &first)?,
            _ => Val::INTERVAL,
            _ if typed => tc.m.pi_dom(ty),
            all.push((
            earlier.push(x);
            if let (Role::Equivalence(left), 0) = (p.role, k) {
            if self.passes_by(tc, p.cx, all.get(k)) {
            let (step, ty) = part(tc, k);
            let here = p.former(k, cx, ty);
            let mut here = p.part(k, all.get(k), ty);
            let new = self.enter(tc, &here)?;
            let of = typed.then(|| tc.m.entry_type(ty, at, k, |_, j| fields.get(j)));
            let of = typed.then(|| tc.m.entry_type(ty, FIELDS, k, |_, j| fields.get(j)));
            let step = Step::Argument(Head::Con(c), k as u32 + 1);
            let step = Step::Field("field", tc.m.terms.labels(labels)[k]);
            let ty = tc.m.entry_type(v, FIELDS, k, |_, j| earlier[j]);
            let x;
            news.extend(new.map(|t| (k, t)));
            None => {
            None if tc.m.kind(f) == Kind::Delay => return Ok(None),
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return self.neutral(tc, p, shown);
            return self.type_under_a_hypothesis(tc, p, v, (sort, face));
            self.blind.insert(x);
            self.trail.pop();
            self.trail.push(step);
            Some(Binder::Cof) => Val::COF_SORT,
            Some(Binder::Proof(face)) => {
            Some(Binder::Term) => Val::NONE,
            Some(it) => it.1,
            Step::Word("body of a λ"),
            tc,
            Val::INTERVAL | Val::COF_SORT => None,
            View::CofSort => Binder::Cof,
            View::Con(c, fields) => self.constructor(tc, p, (c, fields)),
            View::Data(..) | View::Record(..) | View::PathCon(..) => self.constant(tc, p, v),
            View::Ext(..) | View::ExtLam(_) | View::Sub(..) | View::InS(_) | View::Cube(_) => {
            View::Function => match tc.m.kind(v) {
            View::Interval => Binder::Dim,
            View::Lam(..) => self.function(tc, p, v),
            View::Lam(binder, _) => Some(binder),
            View::Pi(..) => self.function_type(tc, p, v),
            View::ProofSort(face) => {
            View::Rec(labels, fields) => self.record(tc, p, (labels, fields)),
            View::RecTy(labels, _) => self.record_type(tc, p, v, labels),
            }
            }
            }
            }
            }
            }
            },
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (c, fields): (ConId, Run<'h>),
        (labels, fields): (Labels, Run<'h>),
        )?;
        all.iter().enumerate().map(one).collect()
        all: Run<'h>,
        all: Run<'h>,
        for (k, &label) in fields.iter().enumerate() {
        for k in 0..all.len() {
        if all.iter().all(|it| it.1.is_none()) {
        if fields.is_empty() {
        if let Role::Map(left) = p.role {
        if let View::ProofSort(face) = tc.m.view(sort) {
        if new.is_none() && body.is_none() {
        if v.neutral() {
        let (cx, x) = self.bind(tc, p.cx, name, dom);
        let (dom, cod) = (self.term(tc, &first, new), self.term(tc, &second, body));
        let (mut cx, mut x) = self.bind(tc, p.cx, name, dom);
        let (mut earlier, mut cx, mut all) = (Vec::new(), p.cx, Vec::new());
        let (name, dom) = (tc.m.terms.binder(tc.m.text_in(v)), tc.m.pi_dom(v));
        let (typed, at) = (tc.builds(c, ty), tc.m.con_ref(c).at);
        let all = self.in_a_row(tc, p, fields, &part)?;
        let all = self.in_a_row(tc, p, fields, &part)?;
        let all = Vec::from_iter(all.iter().map(|it| self.term(tc, &it.0, it.1)));
        let binder = match tc.m.view(dom) {
        let body = self.part(tc, Step::Word("codomain"), &second)?;
        let body = tc.m.app(f, x);
        let cod = if typed { cod(tc.m) } else { Ty::Unknown };
        let cod = |m: &mut Machine| Ty::Of(m.pi_cod(ty, x));
        let dom = match written {
        let dom = tc.m.open(dom);
        let fields = tc.m.terms.labels(labels);
        let first = p.former(0, p.cx, dom);
        let mut news = news.iter().peekable();
        let mut news = Vec::new();
        let name = written.map_or(Name(0), |_| tc.m.terms.binder(tc.m.text_in(f)));
        let new = match sort {
        let new = self.part(
        let one = |(k, v)| match news.next_if(|it| it.0 == k) {
        let part = |tc: &mut Tc, k| {
        let part = |tc: &mut Tc, k| {
        let second = p.former(1, cx, tc.m.pi_cod(v, x));
        let sort = tc.m.open(dom);
        let ty = Self::former(tc, p);
        let ty = Self::former(tc, p);
        let ty = Self::former(tc, p);
        let typed = matches!(tc.m.kind_of(ty), Some(Kind::RecTy | Kind::Record))
        let typed = matches!(tc.m.view(ty), View::Pi(..));
        let v = shown.v;
        let written = match tc.m.view(f) {
        match tc.m.view(v) {
        news: &[(usize, Tm)],
        Ok((!news.is_empty()).then(|| self.filled(tc, p, all, &news, part)))
        Ok(all.map(|all| tc.mk(Node::Con(c, &all))))
        Ok(all.map(|all| tc.mk(Node::Rec(labels, &all))))
        Ok(new.map(|t| tc.m.out().lam(name, binder, t)))
        Ok(Some(tc.m.out().pi(name, dom, cod)))
        Ok(Some(tc.mk(Node::RecTy(labels, &all))))
        p: &Place,
        p: &Place,
        p: &Place,
        p: &Place,
        part: &dyn Fn(&mut Tc<'_, 'h>, usize) -> (Step, Ty),
        part: &dyn Fn(&mut Tc<'_, 'h>, usize) -> (Step, Ty),
        tc.m.force(p.ty.val())
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc: &mut Tc<'_, 'h>,
        tc: &mut Tc<'_, 'h>,
        tc: &mut Tc<'_, 'h>,
        tc: &mut Tc<'_, 'h>,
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
        };
        };
        };
        };
        };
        };
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Res<Option<Tm>> {
    ) -> Res<Option<Tm>> {
    ) -> Res<Option<Vec<Tm>>> {
    ) -> Vec<Tm> {
    /// `part` gives the step to a part and its type, which is not computed for a part that is passed by.
    /// A λ, or a function that the machine has made: of a dimension, or a partial element, which has no part without its type.
    /// The form with what its parts have become; none if no part has changed.
    /// The head form of the place's type, or `NONE`.
    /// The terms of all parts: those in `news`, and the others as they stand.
    /// Visits parts that stand side by side, first to last, and gives the terms of all if one has changed.
    fn constructor<'h>(
    fn filled<'h>(
    fn function(&mut self, tc: &mut Tc, p: &Place, f: Val) -> Res<Option<Tm>> {
    fn function_type(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn in_a_row<'h>(
    fn record<'h>(
    fn record_type(&mut self, tc: &mut Tc, p: &Place, v: Val, labels: Labels) -> Res<Option<Tm>> {
    pub fn former(tc: &mut Tc, p: &Place) -> Val {
    pub fn parts(&mut self, tc: &mut Tc, p: &Place, shown: &Shown) -> Res<Option<Tm>> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! No form's visit is inlined into another's: the stack has to hold `NESTING` places, each with the frames of its own form alone.
//! The parts of types, constructors, records and functions, each with its type, and the form written anew over them.
impl<S: Seeker> Walk<'_, S> {
use antt_values::{Binder, ConId, FIELDS, Kind, Labels, Machine, Name, Node, Run, Tm, Val, View};
use crate::calls::Shown;
use crate::{Res, Tc};
use super::told::{Head, Step};
use super::Ty;
use super::visit::{Place, Role, Seeker, Walk};
}
