// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! λ, `let`, and the patterns that they bind (s4 §4.2, §4.4, §4.11).

use crate::face::{Carried, Read};
use crate::former::Known;
use crate::rules::of_a_term;
use crate::skeleton::Implicit;
use crate::unify::refine_to_product;
use crate::wait::{Late, Site, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res, Sort, told};
use antt_tree::finding::parts::{AtBinder, CheckedOnly};
use antt_tree::finding::{
    CannotInfer, ExpectedFunctionType, ExpectedType, LevelOrigin, Meets, Thing, TypeMismatch,
};
use antt_tree::made::Dead;
use antt_tree::syntax::{ArgLabel, LamBinder, List, Pat, PatId, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{Binder, Name, Tm, Val, View};

/// A λ, from one of its binders on.
#[derive(Clone, Copy)]
struct Lam {
    e: TmId,
    binders: List<LamBinder>,
    /// of the first binder's names
    var: usize,
    known: Known,
    bound: u32,
    body: TmId,
}

impl Lam {
    fn next(self, names: usize) -> Lam {
        let (bound, var) = (self.bound + 1, self.var + 1);
        match var == names {
            true => Lam {
                binders: self.binders.skip(1),
                var: 0,
                known: None,
                bound,
                ..self
            },
            false => Lam { var, bound, ..self },
        }
    }
}

/// What is read when a pattern's names are bound.
#[derive(Clone, Copy)]
enum Then {
    Lam(Lam, Goal),
    Check(TmId, Goal),
    Synth(TmId, bool),
    Type(TmId),
}

/// A pattern, and what it takes apart: a term with its value, the term's context and its type.
#[derive(Clone, Copy)]
pub struct Part {
    pub pat: PatId,
    pub whole: Out,
    pub cx: Cx,
    pub ty: Val,
}

/// The binder that a domain asks of a λ.
pub fn binder_at(dom: Val) -> Binder {
    match dom {
        Val::INTERVAL => Binder::Dim,
        Val::COF_SORT => Binder::Cof,
        _ => Binder::Term,
    }
}

impl El<'_, '_> {
    /// `e` at a goal whose next place is an implicit one of the signature (s4 §4.11)
    pub fn check_ahead(&mut self, cx: Cx, e: TmId, it: Implicit, goal: Goal) -> Res<Out> {
        match self.tree[e] {
            Text::Lam(..) => self.check_form(cx, e, goal),
            Text::Elim { subject: None, .. } if !self.is_bound_outside(cx, goal) => {
                self.check_form(cx, e, goal)
            }
            _ => self.insert(cx, e, it, goal, &mut |el, cx, goal| el.check(cx, e, goal)),
        }
    }

    /// Among the implicit places that are next is an instance, or behind them stands `[φ]`.
    fn is_bound_outside(&mut self, cx: Cx, goal: Goal) -> bool {
        let run = self.places(goal.ahead).map_while(|it| it);
        if run.clone().any(|it| it.instance) {
            return true;
        }
        let run = run.count() as u32;
        let mut ty = self.m.former(goal.ty);
        for level in cx.depth()..cx.depth() + run {
            let dom = self.m.pi_dom(ty);
            let x = self.m.fresh_variable(level, dom).1;
            ty = self.m.pi_cod(ty, x);
            ty = self.m.former(ty);
        }
        matches!(self.m.view(ty), View::Pi(dom, _) if matches!(self.m.node(dom), crate::Node::PrfSort(_)))
    }

    /// Under the Π `pi`, at the variable `x`.
    pub fn past_binder(&mut self, pi: Val, x: Val, goal: Goal) -> Goal {
        Goal {
            ty: self.m.pi_cod(pi, x),
            want: false,
            faces: self.carry(goal.faces, Carried::At(x)),
            ahead: self.place(goal.ahead).1,
        }
    }

    /// A λ that the text does not write.
    pub fn insert(&mut self, cx: Cx, e: TmId, it: Implicit, goal: Goal, read: Read) -> Res<Out> {
        let pi = self.m.former(goal.ty);
        if !matches!(self.m.view(pi), View::Pi(..)) {
            return Err(Finding::internal(
                self.tree.at(e),
                "the type at an implicit place is no function type",
            ));
        }
        let dom = self.m.pi_dom(pi);
        let cx = self.before_the_place(cx, goal.ahead, it.name);
        let (mut inner, x) = self.bind(cx, Called::Hint(it.name), dom);
        if it.instance {
            inner = self.a_candidate(inner, cx.depth());
        }
        let goal = self.past_binder(pi, x, goal);
        let body = read(self, inner, goal)?;
        Ok(Out::term(self.m.out().lam(
            it.name,
            binder_at(dom),
            body.tm,
        )))
    }

    /// A λ against a type (s4 §4.4).
    pub fn check_lam(
        &mut self,
        cx: Cx,
        e: TmId,
        binders: List<LamBinder>,
        body: TmId,
        goal: Goal,
    ) -> Res<Out> {
        let (var, known, bound) = (0, None, 0);
        self.lam(
            cx,
            Lam {
                e,
                binders,
                var,
                known,
                bound,
                body,
            },
            goal,
        )
    }

    fn lam(&mut self, cx: Cx, mut l: Lam, goal: Goal) -> Res<Out> {
        let Some(&binder) = self.tree[l.binders].first() else {
            return self.check(cx, l.body, goal);
        };
        self.m.deeper();
        let cx = self.for_a_lambda(cx, goal.ty);
        if l.bound > 0 {
            let ty = self.m.open(goal.ty);
            let phi = self.partial(ty);
            if let Some(phi) = phi {
                let written = |b: &LamBinder| match *b {
                    LamBinder::Typed(_, a) | LamBinder::Pattern(_, Some(a)) => Some(a),
                    _ => None,
                };
                let types = self.tree[l.binders].iter().filter_map(written);
                self.binders_passed_over(cx, phi, [l.body, l.e], Dead::Binders, types);
            }
            let e = if phi.is_some() { l.body } else { l.e };
            if let Some(out) = self.enter_by(cx, e, goal, &mut |el, cx, g| el.lam(cx, l, g))? {
                return Ok(out);
            }
        }
        match (self.place(goal.ahead).0, binder) {
            (Some(it), LamBinder::Implicit(label, _)) if self.answers(label, it, goal.ahead)? => {}
            (Some(it), _) => {
                let l = Lam {
                    bound: l.bound + 1,
                    ..l
                };
                return self.insert(cx, l.e, it, goal, &mut |el, cx, g| el.lam(cx, l, g));
            }
            (None, LamBinder::Implicit(label, _)) => {
                let written = Thing::Label(label.label.name, label.instance);
                let it = CannotInfer::ImplicitBinderAnswersNothing { written };
                return Err(it.at(label.label.at));
            }
            _ => {}
        }
        let pi = self.m.former(goal.ty);
        match self.m.view(pi) {
            View::Pi(..) => {}
            View::Ext(n, ..) => return self.lam_into_cube(cx, l, (n, pi), goal),
            _ if self.m.blocker(pi).is_some() => {
                let at = self.tree.at(l.e);
                let l = Lam {
                    bound: l.bound.max(1),
                    ..l
                };
                let go = move |el: &mut El, when| match when {
                    When::Ready => el.lam(cx, l, goal),
                    When::Last => Err(el.no_function_type(cx, l, goal.ty)),
                };
                return self.wait(cx, goal.ty, at, Until::Head(pi), Speaks::Refuses, go);
            }
            _ => return Err(self.no_function_type(cx, l, goal.ty)),
        }
        let dom = self.m.pi_dom(pi);
        let (called, written, names) = match binder {
            LamBinder::Var(x) | LamBinder::Implicit(_, x) => (Called::Var(x), None, 1),
            LamBinder::Typed(xs, a) => (Called::Var(self.tree[xs][l.var]), Some(a), xs.len()),
            LamBinder::Pattern(_, a) => (Called::Hint(Name(0)), a, 1),
        };
        let kept = match written {
            Some(a) => self.annotation(cx, (a, l.var + 1 < names), dom, &mut l.known)?,
            None => None,
        };
        let name = match self.binder_name(called) {
            Name(0) => self.m.terms.binder(self.m.text_in(pi)),
            written => written,
        };
        let called = if let Called::Hint(_) = called {
            Called::Hint(name)
        } else {
            called
        };
        let cx = self.before_the_place(cx, goal.ahead, self.m.terms.binder(self.m.text_in(pi)));
        let (bound, x) = self.bind_shown(cx, called, name, dom);
        let mut inner = bound;
        if let Some(a) = kept {
            inner = self.define(inner, Called::Hint(Name(0)), a.val, x);
        }
        let (goal, l) = (self.past_binder(pi, x, goal), l.next(names));
        let mut body = match binder {
            LamBinder::Pattern(pat, _) => {
                let at = self.first_name(pat);
                if let Some(domain_is) = self.binder_sort(dom) {
                    return Err(TypeMismatch::PatternAtABinderSort { domain_is }.at(at));
                }
                let tm = self.m.out().var(0);
                let part = Part {
                    pat,
                    whole: Out { tm, val: x },
                    cx: bound,
                    ty: dom,
                };
                self.take_apart(inner, vec![part], (at, false), Then::Lam(l, goal))?
                    .0
                    .tm
            }
            _ => self.lam(inner, l, goal)?.tm,
        };
        if let Some(a) = kept {
            let (a, x) = (self.weaken(a.tm, cx, bound), self.m.out().var(0));
            body = self.m.out().let_in(Name(0), a, x, body);
        }
        Ok(Out::term(self.m.out().lam(name, binder_at(dom), body)))
    }

    /// Whether `{x}` binds this place. If not, it must name a later one.
    fn answers(&mut self, label: ArgLabel, it: Implicit, ahead: u32) -> Res<bool> {
        let (name, at) = (self.name(label.label.name), label.label.at);
        let fits = |it: Implicit| (it.name, it.instance) == (name, label.instance);
        let mut run = self.places(ahead).map_while(|it| it);
        match run.find(|it| it.name == name) {
            _ if self.places(ahead).flatten().any(fits) => Ok(fits(it)),
            Some(found) => {
                let (binder, binds) = (implicit_thing(found), true);
                Err(TypeMismatch::InOtherBrackets { binder, binds }.at(at))
            }
            None => {
                let here = self
                    .places(ahead)
                    .map_while(|it| it)
                    .map(implicit_thing)
                    .collect();
                let written = Thing::Label(label.label.name, label.instance);
                Err(CannotInfer::NamesNoImplicitOfTheSignature { written, here }.at(at))
            }
        }
    }

    fn no_function_type(&mut self, cx: Cx, l: Lam, ty: Val) -> Finding {
        let name = |x| {
            (
                AtBinder::Name {
                    written: Thing::Var(x),
                },
                self.tree[x].at,
            )
        };
        let (binder, at) = match self.tree[l.binders][0] {
            LamBinder::Var(x) | LamBinder::Implicit(_, x) => name(x),
            LamBinder::Typed(xs, _) => name(self.tree[xs][l.var]),
            LamBinder::Pattern(p, _) => match self.tree[p] {
                Pat::Tuple(_) => (AtBinder::TuplePattern, self.tree.at(l.e)),
                _ => (AtBinder::PatternOfARecord, self.tree.at(l.e)),
            },
        };
        let head = self.m.former(ty);
        match self.m.blocker(head) {
            Some(b) => ExpectedFunctionType::LambdaAtAnOpenType {
                undetermined: told::blank(b),
            },
            None => ExpectedFunctionType::LambdaAtNoFunctionType {
                at: binder,
                bound_already: l.bound,
                expected: self.show(cx, ty),
            },
        }
        .at(at)
    }

    /// Compares the type written on a binder, perhaps for later names too, with the domain. Returns that type if it stays in the term
    /// (s4 §4.4).
    fn annotation(
        &mut self,
        cx: Cx,
        a: (TmId, bool),
        dom: Val,
        known: &mut Known,
    ) -> Res<Option<Out>> {
        if self.now.around > 0 || self.now.inside {
            return self.meets_the_domain(cx, a, dom, known);
        }
        self.until_it_ends(|el| {
            el.now.annotates = true;
            el.meets_the_domain(cx, a, dom, known)
        })
    }

    /// `shared`: the annotation `a` serves more names than one.
    fn meets_the_domain(
        &mut self,
        cx: Cx,
        (a, shared): (TmId, bool),
        dom: Val,
        known: &mut Known,
    ) -> Res<Option<Out>> {
        let read = self.type_of_group(cx, a, known);
        // (the comparison with the domain may wake the calls that wait in the annotation, for all names that share it)
        if let (true, Some((Some(_), first, _))) = (shared, *known) {
            self.serves_another(first);
        }
        self.now.annotates = false;
        let (at, (written, sort)) = (self.tree.at(a), read?);
        if sort == Sort::Proof {
            return Err(TypeMismatch::BinderAnnotatedAsAProof.at(at));
        }
        let refuse = |el: &mut Self, reason| {
            let (expected, actual) = (el.show(cx, dom), el.show_tm(cx, written.tm));
            TypeMismatch::AnnotationAgainstTheDomain {
                expected,
                actual,
                reason,
            }
            .at(at)
        };
        if sort.binder().is_some() {
            return if written.val == dom {
                Ok(None)
            } else {
                Err(refuse(self, None))
            };
        }
        let (late, stays) = (Late::Types, !self.ambient(cx).declared_type);
