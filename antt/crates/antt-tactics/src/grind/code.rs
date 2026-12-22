































                        all,
                        leaned_on: true,
                    .count();
                    .take_while(|&&x| !terms.mentions(x, 0, under))
                    bound.push(earlier[1]);
                    bound.push(self.tc.rigid(dom).1);
                    dom
                    let (dom, pi) = self.tc.term_pi(ty)?;
                    let ls = m.levels(&vec![zero; n]);
                    let n = m.terms.levels(m.terms.levels_at(t)?).len();
                    let x = value(self, bound, c);
                    Mode {
                    of
                    return None;
                    self.tc.m.pi_cod(pi, bound[under])
                    Some(m.at_levels(t, ls))
                    ty = self.tc.m.pi_cod(pi, x);
                    under,
                    Val::NONE
                    w,
                    x,
                    |((&t, k), leaned_on)| self.a_type_in(w, t, k, Mode { leaned_on, ..mode });
                    },
                !native && (sealed || m.is_an_axiom(d))
                &args[..self.tc.m.data(d).params.len() + self.tc.m.data(d).sorts.len()]
                (at, m.out().app(e, &vars), given)
                )
                *met.entry(then).or_insert(now) != now
                ..mode
                _ => break,
                _ => {
                _ if more == 0 => Val::NONE,
                all: mode.all && !cube,
                bound.push(self.tc.rigid(earlier[k]).1);
                break;
                codes.first.entry(other).or_insert(plan);
                f
                free = (args.iter())
                Head::Code(code, other)
                leaned_on: false,
                let (ls, args, sort) = (m.levels_at(v), m.parts(v).from(2), m.part(v, 1).as_nat()?);
                let (native, m) = (self.is_native(w.lv, f), &mut *self.tc.m);
                let (other, codes) = (self.tc.app(e, args), &mut self.terms.codes);
                let [now, then] = [now, then].map(|t| self.levelless(t));
                let a = self.part(w, a, 0, Mode { leaned_on, ..mode });
                let at = m.push_all(Scope::empty(self.cx.env.lv), args.iter());
                let b = self.a_type_in(w, b, 1, mode);
                let e = m.elim_node(DataId(m.aux(v)), sort as u32, ls);
                let e = self.tc.m.elim_node(d, sort, ls);
                let each =
                let f = value(self, bound, f);
                let fields = Vec::from_iter(fields.iter().zip(0..).zip(named).map(each));
                let front = self.tc.app(f, &args[..free]);
                let given = (args.len() as u32).checked_sub(shared)?;
                let it = self.part(w, body, lams, mode);
                let leaned_on = mode.leaned_on || top && k < types;
                let leaned_on = self.tc.m.terms.mentions(b, 0, 1);
                let named = self.tc.m.named_later(fields);
                let Node::Elim(.., shared, _) = m.node(e) else {
                let plan = codes.first[&t].clone();
                let sealed = m.is_sealed(d) && !m.unfolds(d, w.lv.held());
                let then = self.code_plan(code, closure).skeleton;
                let vars = Vec::from_iter((given..given + shared).rev().map(|x| m.out().var(x)));
                Node::App(..) if k > 0 => self.tc.term_pi(ty).map_or(Val::NONE, |(dom, pi)| {
                Node::App(..) | Node::Pi(..) | Node::RecTy(..) | Node::The(..) | Node::Let(..) => {
                Node::Con(..) | Node::Rec(..) => self.type_of_entry(ty, t, k, &earlier),
                Node::Lam(Binder::Term, _) => {
                Node::Let(..) if k == 2 => {
                Node::Proj(..) => Val::NONE,
                Node::The(..) | Node::Let(..) if k == 1 => earlier[0],
                Node::Type(_) => Some(m.out().mk(Node::Type(zero))),
                plain,
                return false;
                self.a_type_in(
                self.part(w, front, under, mode)
                self.skeleton(w, f, under, mode)
                self.skeleton(w, x, under, Mode { all, leaned_on })
                self.tc.m.out().lams(lams, it)
                self.tc.mk(Node::Pi(a, b))
                self.tc.mk(Node::RecTy(labels, &fields))
                self.type_of_function(f)
                text,
                }
                }
                }
                }
                }),
                };
            (Code::Cases, Node::App(..)) => self.cases(w, text, 0, mode, true),
            (Code::Cases, Node::App(e, args)) if let Node::Elim(d, ..) = terms.node(e) => {
            (Code::Pi, Node::Pi(a, b)) => {
            (Code::RecTy, Node::RecTy(labels, fields)) => {
            (cx, x) = self.tc.m.assume_so(cx, dom, false);
            (n, body) = (n + 1, inner);
            .codes
            .codes
            .insert((text, part, of == Val::NONE)))
            .remove(&(text, part, of == Val::NONE));
            .silent
            .silent
            .terms
            _ => &[],
            _ => false,
            _ => head,
            _ => Mode {
            _ => return None,
            _ => return self.tc.own_type(f).unwrap_or(Val::NONE),
            _ => self.force(of),
            _ => self.is_a_constant(t),
            _ => self.over_skeletons(w, text, 0, mode),
            _ => terms.kids(t).collect(),
            all,
            App(..) if self.tc.m.terms.cases(t).is_some() => false,
            App(..) | Pi(..) | RecTy(..) | Ext(..) | ExtApp(..) | The(..) => true,
            at = self.tc.m.app(at, x);
            Con(c, _) => !self.typed(c),
            doms.push(dom);
            done,
            each,
            earlier.push(value(self, bound, c));
            false => self.part(w, t, under, mode),
            false => t,
            found = self.used_in(it, bound, c, its);
            if found.is_some() {
            if let Node::Pi(..) | Node::RecTy(..) = terms.node(t) {
            if top && k < params {
            Kind::Cases if !m.terms.rooted(m.text_in(v)) => (m.scope_of(v), m.text_in(v), 0),
            Kind::ElimPart => {
            leaned_on: false,
            leaned_on: types.iter().any(|&t| terms.mentions(t, x, x + 1)),
            let (f, args) = terms.applied(t);
            let (Head::Code(code, now), closure) = (self.head(n), self.node(n).val) else {
            let (lams, body) = self.tc.m.terms.lams(x);
            let args = Vec::from_iter(args.iter().map(|&x| value(self, bound, x)));
            let args = Vec::from_iter(args[free..].iter().map(each));
            let dom = self.tc.m.out().var(2 * k);
            let dom = self.type_in(self.cx, x)?;
            let each = |&x| self.skeleton(w, x, under, mode);
            let f = if mode.all && !terms.mentions(f, 0, under) && self.text_is_shut(w, f) {
            let its = match terms.node(t) {
            let mut free = 0;
            let x;
            let zero = self.tc.m.level_nat(0);
            lv,
            Node::App(..) => Vec::from_iter([f].iter().chain(&*args).map(|&x| (x, 0))),
            Node::App(..) => {
            Node::Con(c, []) => !self.typed(c),
            Node::Elim(d, written, ls, ..) if written != sort => {
            Node::Nat(_) | Node::Big(_) | Node::Char(_) | Node::Str(_) => true,
            Node::Pi(..) | Node::RecTy(..) | Node::Ext(..) | Node::Con(..) | Node::Rec(..) => mode,
            None => self.is_a_path(f),
            None => self.is_a_path(f),
            parts,
            place,
            plain: true,
            return head;
            return head;
            return known.clone();
            return known;
            return of.some();
            return self.cases(w, t, under, mode, false);
            return self.keeps((text, lv), plan);
            return self.part(w, t, under, mode);
            return self.tc.app(f, &args);
            return self.type_taking(it.v, &args, of);
            return t;
            self.tc.m.is_closure(closure) && {
            self.tc.m.rewrite(t, &mut |m, t, _| match m.node(t) {
            self.tc.mk(Node::Pi(dom, cod))
            Some((d, _)) => {
            Some(_) => !self.is_native(self.tc.m.scope_of(closure).lv, f),
            Some(Kind::Cases) => self.tc.m.elim_part(f, None),
            Some(Kind::ElimPart | Kind::DataPart | Kind::RecordPart | Kind::PathConPart) => f,
            t = r;
            terms.flags(t) & DIM != 0 && !matches!(terms.node(t), Node::Lam(Binder::Term, _));
            text: self.tc.m.out().var(x),
            true => self.skeleton(w, t, under, mode),
            true => self.tc.m.substitute(t, &|m, x| m.out().var(x - under)),
            unreachable!("cases")
            unreachable!("cases")
            Var(_) | Def(..) | Proj(..) | Data(..) | Record(..) | Type(_) => true,
            w.parts.len() as u32 - 1
            w.parts.push(Part {
            w.place.remove(&text);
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
            } else if terms.loose(f) == 0 {
            } else if top && k >= types && self.is_a_constant(body) {
            } else {
            } else {
            })
            });
            },
            };
            };
            };
        &mut self,
        (closure, of): (Val, Val),
        (codes.first.entry(plan.skeleton)).or_insert_with(|| plan.clone());
        (codes.plans).insert((text, lv, self.how.means.parts), plan.clone());
        (head && ends && free(f) && args[..front].iter().all(|&x| free(x))).then_some(())?;
        (least == u32::MAX || terms.mentions(t, least, least + 1)).then_some(())?;
        (self
        (self.tc.m.terms.loose(part) > 0).then_some(())?;
        .then_some(())?;
        // (where a text has once told nothing, it is not gone through again)
        // Domain k is variable k, under k binders; the end is variable n, under all.
        // What stands in a form of the cube may have to agree on a face.
        bound.truncate(under);
        doms.push(end);
        doms.reverse();
        for &x in args {
        for (k, &(c, more)) in kids.iter().enumerate() {
        found
        found
        if f == here {
        if free && (self.is_a_path(t) || mode.all && light() && self.stands_alone(t)) {
        if let Node::App(..) = terms.node(t) {
        if let Some(&known) = w.done.get(&(t, under, mode)).filter(|_| !w.each) {
        if let Some(known) = (self.terms.codes.plans).get(&(text, lv, self.how.means.parts)) {
        if let Some(plan) = self.its_own_skeleton(code, text, lv) {
        if loose <= under && (!mode.all || free) {
        if t == here {
        if terms.cases(t).is_some() {
        if w.each {
        kept!(self.terms.codes.levelless, t, {
        let (at, cases, given) = match m.kind_of(v)? {
        let (at, text) = (self.tc.m.scope_of(closure), self.tc.m.text_in(closure));
        let (f, args) = terms.applied(body);
        let (f, args) = terms.applied(t);
        let (f, at) = (self.tc.app(f, &args[..front]), self.tc.m.scope_of(closure));
        let (loose, free) = (terms.loose(t), !self.tc.m.names_inner(t, under as usize));
        let (mut cx, mut doms, mut at) = (self.cx, Vec::new(), f);
        let (mut earlier, mut found) = (Vec::new(), None);
        let (mut n, mut body) = (0, self.tc.m.text_in(closure));
        let (params, all) = (data.params.len(), self.how.means.parts && mode.all);
        let (parts, place, done) = Default::default();
        let (plan, codes) = (Rc::new(plan), &mut self.terms.codes);
        let (terms, under) = (self.tc.m.terms, bound.len());
        let (text, lv) = (self.tc.m.text_in(closure), self.tc.m.scope_of(closure).lv);
        let (ty, args) = self.tc.m.function(f);
        let (written, text) = (text, self.tc.m.as_computed(text));
        let all = (0..).zip(self.tc.m.terms.levels(levels).iter().copied());
        let all = self.how.means.parts || short;
        let args = Vec::from_iter(args.iter().enumerate().map(each));
        let body = m.out().app(cases, &rest);
        let cases = m.shift(cases, more);
        let cube =
        let data = self.tc.m.data(d);
        let each = short && (code != Code::Cases || self.how.means.parts);
        let each = |(c, more)| self.skeleton(w, c, under + more, mode);
        let each = |(k, &x): (usize, &Tm)| {
        let end = end.some().or_else(|| self.type_in(cx, at))?;
        let ends = (args[front..].iter().rev().zip(0..)).all(|(&x, k)| terms.var(x) == Some(k));
        let f = match self.tc.m.kind_of(f) {
        let f = self.tc.m.open(f);
        let first = self.tc.m.out().var(2 * n);
        let found = (0..self.terms.len() as u32).map(N).any(|n| {
        let free = Vec::from_iter(self.tc.m.free(text, false));
        let free = |t| !terms.mentions(t, 0, n as u32);
        let front = args.len().checked_sub(n)?;
        let head = match terms.def(f) {
        let Head::Code(code, t) = head else {
        let here = self.tc.m.shift(it.part, under as u32);
        let it = self.tc.m.closed(lv, f);
        let k = *w.place.entry(text).or_insert_with(|| {
        let kids = match terms.node(t) {
        let kids = Vec::from_iter(terms.kids(t).map(each));
        let least = terms.least(it.part).saturating_add(under as u32);
        let light = || loose > 0 || terms.weight(t) <= 8;
        let m = &mut *self.tc.m;
        let mode = match terms.node(t) {
        let mode = Mode {
        let more = m.terms.cases(cases)?.1 as u32 + 1 - given;
        let mut met = Map::default();
        let mut ty = match terms.node(t) {
        let n = doms.len() as u32;
        let new = self.over_skeletons(w, t, under, mode);
        let Node::App(e, args) = self.tc.m.node(t) else {
        let Node::App(e, args) = self.tc.m.node(t) else {
        let Node::Elim(d, ..) = self.tc.m.node(e) else {
        let outer = std::mem::replace(&mut self.how.means.parts, true);
        let part = |x| Part {
        let parts = free.into_iter().map(part).collect();
        let parts = std::mem::take(&mut w.parts);
        let plain = self.is_a_path(t) || self.tc.m.terms.children(t).is_empty();
        let rest = Vec::from_iter((0..given + more).rev().map(|x| m.out().var(x)));
        let short = self.tc.m.terms.weight(text) < u8::MAX;
        let size = takes.then(|| terms.sizes(text, VERY_LONG))?;
        let skeleton = match (code, self.tc.m.node(text)) {
        let skeleton = self.at_levels(skeleton, lv.levels());
        let skeleton = self.at_levels(text, lv.levels());
        let skeleton = self.tc.unnamed(skeleton);
        let takes = matches!(code, Code::Lam | Code::Cases) && terms.weight(text) == u8::MAX;
        let terms = self.tc.m.terms;
        let terms = self.tc.m.terms;
        let terms = self.tc.m.terms;
        let terms = self.tc.m.terms;
        let text = match under > 0 && self.tc.m.terms.loose(t) > 0 {
        let ty = (0..n).rev().fold(first, |cod, k| {
        let ty = self.used_in(&Use { at, part, v }, &mut Vec::new(), text, of)?;
        let types = match (code, terms.node(text)) {
        let types = params + data.sorts.len();
        let value = |s: &mut Self, bound: &[Val], x| s.tc.m.later_with(it.at, bound, x);
        let w = &mut Walk {
        let whole = m.out().lams(more, body);
        match self.tc.m.names_inner(t, under as usize) {
        match self.tc.m.node(e) {
        match self.tc.m.node(t) {
        match self.tc.m.node(t) {
        match self.tc.m.terms.def(f) {
        matches!(self.view(it), Rigid(..) | Call(..)) && self.tc.m.is_operation(it)
        new
        part: Tm,
        plan
        self.descend();
        self.descend();
        self.how.means.parts = outer;
        self.keeps((written, lv), Plan { skeleton, parts })
        self.names_no_more_than(ty, closure).then_some(ty)
        self.probe();
        self.tc.app(e, &args)
        self.tc.m.along(ty, args, false)
        self.tc.m.out().remake(t, &kids)
        self.tc.m.out().var(under + k)
        self.tc.m.terms.var(t).is_some()
        self.tc.with_levels(t, &Vec::from_iter(all))
        self.terms
        self.toil(size.0);
        size.1.is_none().then_some(())?;
        Some(m.eval_in(at, whole))
        Some(Plan { skeleton, parts })
        Some(self.tc.m.eval_with(at, &vec![Val::STAR; n], f))
        Some(self.tc.m.eval_with(Scope::empty(self.cx.env.lv), &doms, ty))
        use antt_values::View::{Call, Rigid};
        use Node::*;
        v: Val,
        w.done.insert((t, under, mode), new);
        w.parts[k as usize].leaned_on |= mode.leaned_on;
        while let Node::Lam(Binder::Term, inner) = terms.node(body) {
        while let Node::Proj(r, _) = self.tc.m.node(t) {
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
        })
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Option<Val> {
    /// `f` is the name of a definition.
    /// `t` stands under the variables `bound`, and is of type `of` if that is told.
    /// A function that does not compute at any arguments: a sealed definition, an axiom, a variable or its field.
    /// a variable or a field of one, a literal, a constant: it takes no computing
    /// A variable, or a field of one.
    /// A very long text is its own skeleton, over its variables.
    /// An eliminator at its parameters, motives and methods. `top`: it is the code itself.
    /// as terms of the closure's environment
    /// calls, literals and constants too, and not only variables and their fields
    /// Cases that are short of their subject, as the λ that waits for it.
    /// Each place has a part of its own, so that the skeleton does not depend on whether two parts are written alike. Not so in a
    /// for each skeleton, the first plan that gave it
    /// it stands in a type on which the rest may depend
    /// It tells its type, or is a type.
    /// its free variables, in their order, stand for the parts
    /// long text, nor as a rule in cases.
    /// native operation.
    /// The node over the skeletons of its children.
    /// The same cases under the eliminator of this sort.
    /// The text with 0 for each level, as a key.
    /// The type of a function that takes these arguments, if they tell theirs, to a value of type `end`, or to one that tells it.
    /// The type that the text of a closure, which is of type `of`, gives to its part `v` by the way it uses it.
    /// The variable that stands for `t`, which names none of the innermost `under` binders.
    /// Two codes that were read have different skeletons, and would have one under `Means::parts`.
    /// η: `f` for `λ x̄. f x̄`, where `f` names none of these binders and is headed by a variable, its field or a definition that is no
    all: bool,
    at: Scope,
    done: Map<(Tm, u32, Mode), Tm>,
    each: bool,
    fn a_type_in(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
    fn at_levels(&mut self, t: Tm, levels: Levels) -> Tm {
    fn cases(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode, top: bool) -> Tm {
    fn is_a_constant(&self, t: Tm) -> bool {
    fn is_a_path(&self, mut t: Tm) -> bool {
    fn is_native(&mut self, lv: Lenv, f: Tm) -> bool {
    fn its_own_skeleton(&mut self, code: Code, text: Tm, lv: Lenv) -> Option<Plan> {
    fn keeps(&mut self, (text, lv): (Tm, Lenv), plan: Plan) -> Rc<Plan> {
    fn over_skeletons(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
    fn part(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
    fn skeleton(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
    fn stands_alone(&self, t: Tm) -> bool {
    fn text_is_shut(&mut self, w: &Walk, f: Tm) -> bool {
    fn type_taking(&mut self, f: Val, args: &[Val], end: Val) -> Option<Val> {
    fn used_in(&mut self, it: &Use, bound: &mut Vec<Val>, t: Tm, of: Val) -> Option<Val> {
    leaned_on: bool,
    levelless: Map<Tm, Tm>,
    lv: Lenv,
    part: Tm,
    parts: Vec<Part>,
    place: Map<Tm, u32>,
    plans: Map<(Tm, Lenv, bool), Rc<Plan>>,
    pub first: Map<Tm, Rc<Plan>>,
    pub fn codes_may_meet(&mut self) -> bool {
    pub leaned_on: bool,
    pub parts: Vec<Part>,
    pub plain: bool,
    pub skeleton: Tm,
    pub text: Tm,
    pub(super) fn as_a_lambda(&mut self, v: Val) -> Option<Val> {
    pub(super) fn at_sort(&mut self, head: Head, sort: u32) -> Head {
    pub(super) fn code_plan(&mut self, code: Code, closure: Val) -> Rc<Plan> {
    pub(super) fn levelless(&mut self, t: Tm) -> Tm {
    pub(super) fn shorter(&mut self, closure: Val) -> Option<Val> {
    pub(super) fn type_by_use(
    pub(super) fn type_of_function(&mut self, f: Val) -> Val {
    silent: Set<(Tm, Tm, bool)>,
    v: Val,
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! binders, and these parts are read as terms.
//! Code: a text under binders is read as its *skeleton*, the text with a variable for each largest part that names none of its
/// A closure's text, taken apart.
/// A part of the text of a closure, and its value.
/// How far parts are taken out.
/// The nodes of a text past which it is not taken apart.
const VERY_LONG: u64 = 1_000;
impl Search<'_, '_, '_> {
pub struct Codes {
pub struct Part {
pub struct Plan {
struct Mode {
struct Use {
struct Walk {
use antt_values::{Binder, DIM, DataId, Kind, Lenv, Levels, Map, Node, Scope, Set, Tm, Val};
use std::rc::Rc;
use super::Search;
use super::terms::{Code, Head, N};
use super::trail::kept;
}
}
}
}
}
}
}
