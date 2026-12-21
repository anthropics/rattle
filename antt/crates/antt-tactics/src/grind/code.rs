// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code: a text under binders is read as its *skeleton*, the text with a variable for each largest part that names none of its
//! binders, and these parts are read as terms.

use super::Search;
use super::terms::{Code, Head, N};
use super::trail::kept;
use antt_values::{Binder, DIM, DataId, Kind, Lenv, Levels, Map, Node, Scope, Set, Tm, Val};
use std::rc::Rc;

/// The nodes of a text past which it is not taken apart.
const VERY_LONG: u64 = 1_000;

/// A closure's text, taken apart.
pub struct Plan {
    /// its free variables, in their order, stand for the parts
    pub skeleton: Tm,
    /// as terms of the closure's environment
    pub parts: Vec<Part>,
}

#[derive(Clone, Copy)]
pub struct Part {
    pub text: Tm,
    /// a variable or a field of one, a literal, a constant: it takes no computing
    pub plain: bool,
    /// it stands in a type on which the rest may depend
    pub leaned_on: bool,
}

#[derive(Default)]
pub struct Codes {
    plans: Map<(Tm, Lenv, bool), Rc<Plan>>,
    /// for each skeleton, the first plan that gave it
    pub first: Map<Tm, Rc<Plan>>,
    levelless: Map<Tm, Tm>,
    silent: Set<(Tm, Tm, bool)>,
}

/// How far parts are taken out.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Mode {
    /// calls, literals and constants too, and not only variables and their fields
    all: bool,
    leaned_on: bool,
}

/// A part of the text of a closure, and its value.
struct Use {
    at: Scope,
    part: Tm,
    v: Val,
}

struct Walk {
    lv: Lenv,
    /// Each place has a part of its own, so that the skeleton does not depend on whether two parts are written alike. Not so in a
    /// long text, nor as a rule in cases.
    each: bool,
    parts: Vec<Part>,
    place: Map<Tm, u32>,
    done: Map<(Tm, u32, Mode), Tm>,
}

impl Search<'_, '_, '_> {
    /// Two codes that were read have different skeletons, and would have one under `Means::parts`.
    pub fn codes_may_meet(&mut self) -> bool {
        let outer = std::mem::replace(&mut self.how.means.parts, true);
        let mut met = Map::default();
        let found = (0..self.terms.len() as u32).map(N).any(|n| {
            let (Head::Code(code, now), closure) = (self.head(n), self.node(n).val) else {
                return false;
            };
            self.tc.m.is_closure(closure) && {
                let then = self.code_plan(code, closure).skeleton;
                let [now, then] = [now, then].map(|t| self.levelless(t));
                *met.entry(then).or_insert(now) != now
            }
        });
        self.how.means.parts = outer;
        found
    }

    pub(super) fn code_plan(&mut self, code: Code, closure: Val) -> Rc<Plan> {
        let (text, lv) = (self.tc.m.text_in(closure), self.tc.m.scope_of(closure).lv);
        if let Some(known) = (self.terms.codes.plans).get(&(text, lv, self.how.means.parts)) {
            return known.clone();
        }
        if let Some(plan) = self.its_own_skeleton(code, text, lv) {
            return self.keeps((text, lv), plan);
        }
        let (written, text) = (text, self.tc.m.as_computed(text));
        let (parts, place, done) = Default::default();
        let short = self.tc.m.terms.weight(text) < u8::MAX;
        let each = short && (code != Code::Cases || self.how.means.parts);
        let w = &mut Walk {
            lv,
            each,
            parts,
            place,
            done,
        };
        let all = self.how.means.parts || short;
        let mode = Mode {
            all,
            leaned_on: false,
        };
        let skeleton = match (code, self.tc.m.node(text)) {
            (Code::Cases, Node::App(..)) => self.cases(w, text, 0, mode, true),
            (Code::Pi, Node::Pi(a, b)) => {
                let leaned_on = self.tc.m.terms.mentions(b, 0, 1);
                let a = self.part(w, a, 0, Mode { leaned_on, ..mode });
                let b = self.a_type_in(w, b, 1, mode);
                self.tc.mk(Node::Pi(a, b))
            }
            (Code::RecTy, Node::RecTy(labels, fields)) => {
                let named = self.tc.m.named_later(fields);
                let each =
                    |((&t, k), leaned_on)| self.a_type_in(w, t, k, Mode { leaned_on, ..mode });
                let fields = Vec::from_iter(fields.iter().zip(0..).zip(named).map(each));
                self.tc.mk(Node::RecTy(labels, &fields))
            }
            _ => self.over_skeletons(w, text, 0, mode),
        };
        let skeleton = self.at_levels(skeleton, lv.levels());
        let skeleton = self.tc.unnamed(skeleton);
        let parts = std::mem::take(&mut w.parts);
        self.keeps((written, lv), Plan { skeleton, parts })
    }

    fn keeps(&mut self, (text, lv): (Tm, Lenv), plan: Plan) -> Rc<Plan> {
        let (plan, codes) = (Rc::new(plan), &mut self.terms.codes);
        (codes.first.entry(plan.skeleton)).or_insert_with(|| plan.clone());
        (codes.plans).insert((text, lv, self.how.means.parts), plan.clone());
        plan
    }

    /// A very long text is its own skeleton, over its variables.
    fn its_own_skeleton(&mut self, code: Code, text: Tm, lv: Lenv) -> Option<Plan> {
        let terms = self.tc.m.terms;
        let takes = matches!(code, Code::Lam | Code::Cases) && terms.weight(text) == u8::MAX;
        let size = takes.then(|| terms.sizes(text, VERY_LONG))?;
        self.toil(size.0);
        size.1.is_none().then_some(())?;
        let types = match (code, terms.node(text)) {
            (Code::Cases, Node::App(e, args)) if let Node::Elim(d, ..) = terms.node(e) => {
                &args[..self.tc.m.data(d).params.len() + self.tc.m.data(d).sorts.len()]
            }
            _ => &[],
        };
        let free = Vec::from_iter(self.tc.m.free(text, false));
        let part = |x| Part {
            text: self.tc.m.out().var(x),
            plain: true,
            leaned_on: types.iter().any(|&t| terms.mentions(t, x, x + 1)),
        };
        let parts = free.into_iter().map(part).collect();
        let skeleton = self.at_levels(text, lv.levels());
        Some(Plan { skeleton, parts })
    }

    fn a_type_in(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
        match self.tc.m.names_inner(t, under as usize) {
            true => self.skeleton(w, t, under, mode),
            false => self.part(w, t, under, mode),
        }
    }

    /// The variable that stands for `t`, which names none of the innermost `under` binders.
    fn part(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
        let text = match under > 0 && self.tc.m.terms.loose(t) > 0 {
            true => self.tc.m.substitute(t, &|m, x| m.out().var(x - under)),
            false => t,
        };
        let plain = self.is_a_path(t) || self.tc.m.terms.children(t).is_empty();
        if w.each {
            w.place.remove(&text);
        }
        let k = *w.place.entry(text).or_insert_with(|| {
            w.parts.push(Part {
                text,
                plain,
                leaned_on: false,
            });
            w.parts.len() as u32 - 1
        });
        w.parts[k as usize].leaned_on |= mode.leaned_on;
        self.tc.m.out().var(under + k)
    }

    /// The type that the text of a closure, which is of type `of`, gives to its part `v` by the way it uses it.
    pub(super) fn type_by_use(
        &mut self,
        (closure, of): (Val, Val),
        part: Tm,
        v: Val,
    ) -> Option<Val> {
        let (at, text) = (self.tc.m.scope_of(closure), self.tc.m.text_in(closure));
        (self.tc.m.terms.loose(part) > 0).then_some(())?;
        // (where a text has once told nothing, it is not gone through again)
        (self
            .terms
            .codes
            .silent
            .insert((text, part, of == Val::NONE)))
        .then_some(())?;
        let ty = self.used_in(&Use { at, part, v }, &mut Vec::new(), text, of)?;
        self.terms
            .codes
            .silent
            .remove(&(text, part, of == Val::NONE));
        self.names_no_more_than(ty, closure).then_some(ty)
    }

    /// `t` stands under the variables `bound`, and is of type `of` if that is told.
    fn used_in(&mut self, it: &Use, bound: &mut Vec<Val>, t: Tm, of: Val) -> Option<Val> {
        self.descend();
        let (terms, under) = (self.tc.m.terms, bound.len());
        let here = self.tc.m.shift(it.part, under as u32);
        let least = terms.least(it.part).saturating_add(under as u32);
        if t == here {
            return of.some();
        }
        (least == u32::MAX || terms.mentions(t, least, least + 1)).then_some(())?;
        let (f, args) = terms.applied(t);
        let value = |s: &mut Self, bound: &[Val], x| s.tc.m.later_with(it.at, bound, x);
        if f == here {
            let args = Vec::from_iter(args.iter().map(|&x| value(self, bound, x)));
            return self.type_taking(it.v, &args, of);
        }
        let mut ty = match terms.node(t) {
            Node::App(..) => {
                let f = value(self, bound, f);
                self.type_of_function(f)
            }
            _ => self.force(of),
        };
        let kids = match terms.node(t) {
            Node::App(..) => Vec::from_iter([f].iter().chain(&*args).map(|&x| (x, 0))),
            _ => terms.kids(t).collect(),
        };
        let (mut earlier, mut found) = (Vec::new(), None);
        for (k, &(c, more)) in kids.iter().enumerate() {
            let its = match terms.node(t) {
                Node::App(..) if k > 0 => self.tc.term_pi(ty).map_or(Val::NONE, |(dom, pi)| {
                    let x = value(self, bound, c);
                    ty = self.tc.m.pi_cod(pi, x);
                    dom
                }),
                Node::Lam(Binder::Term, _) => {
                    let (dom, pi) = self.tc.term_pi(ty)?;
                    bound.push(self.tc.rigid(dom).1);
                    self.tc.m.pi_cod(pi, bound[under])
                }
                Node::Con(..) | Node::Rec(..) => self.type_of_entry(ty, t, k, &earlier),
                Node::The(..) | Node::Let(..) if k == 1 => earlier[0],
                Node::Let(..) if k == 2 => {
                    bound.push(earlier[1]);
                    of
                }
                Node::App(..) | Node::Pi(..) | Node::RecTy(..) | Node::The(..) | Node::Let(..) => {
                    Val::NONE
                }
                Node::Proj(..) => Val::NONE,
                _ if more == 0 => Val::NONE,
                _ => break,
            };
            found = self.used_in(it, bound, c, its);
            if found.is_some() {
                break;
