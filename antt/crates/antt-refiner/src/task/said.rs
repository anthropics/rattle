









                        (_, Datum::Item(head)),
                        (_, Datum::Number(_, k)),
                        (_, Datum::Place(at)),
                        *ty = self.show_found(met.cx, find).0;
                        .for_each(|&ty| note(&mut Datum::Term(ty, Vec::new())));
                        .var(met.cx.depth() + handed.entries_past() as u32 - 1 - *l);
                        binder,
                        by_result,
                        head,
                        let find = |el: &mut Self| el.beneath_its_binders(&s, *ty, binders);
                    && let [
                    (Thing::Item(*head), sym(self.m.name(binder)), false);
                    *at,
                    ] = row[..]
                    _ => Thing::Implicit(binder),
                    BlankOrigin::Implicit {
                    el.m.out()
                    if let (Datum::Term(_, binders), Some(ty)) = (&**t, ty) {
                    let it = self.level_left_out(Thing::Item(head), k as usize, at);
                    note(t);
                    s.levels.extend(self.m.terms.atom(it).map(|it| it.0));
                    shown(self, t);
                    Some(Datum::Flag(true)) => Thing::Instance(binder),
                    Some(m.out().var(under + count - 1 - (id.0 - first)))
                    ty.iter()
                    unreachable!("a row")
                    }
                    },
                (
                (its.at, its.what)
                )
                *it = Datum::Written(el.show_tm(met.cx, x).0, Vec::new());
                *root = el.show_found(met.cx, find).0;
                .map(|goal| ("@goal".into(), term(self.show(met.cx, goal.ty)))),
                _ => (!m.terms.hole(t)).then_some(t),
                bound.push((it.clone(), self.bind(cx, Called::Hint(name), ty).0));
                bound.truncate(k);
                Datum::Kernel(t, ty) => {
                Datum::Kernel(t, ty) => {
                if let Datum::Row(row) = row
                it => note(it),
                it => shown(self, it),
                let (head, binder, by_result) =
                let (name, ty) = (self.m.name(&it.0), self.eval(cx, ty));
                let (t, binders) = (*root, std::mem::take(binders));
                let binder = match field(row, "instance") {
                let Datum::Row(row) = row else {
                let find = |el: &mut Self| el.beneath_its_binders(&s, t, &binders);
                let it = it.unwrap_or_else(|| self.mk(Node::Star));
                let it = self.unless_it_stops(|el| el.a_blank_to_show(&s, &row));
                let its = self.origin(s.handed.numbered(*k as u32).blank());
                let x =
                let x = el.in_context(handed, &[], x);
                Node::Blank(id) if id.0 >= first => {
                None => *it = Datum::Absent,
                roots.extend([*root].into_iter().chain(binders.iter().map(|it| it.1)));
                s.blanks.push(it);
                Some(p) => *k = p - antt_values::FIRST_BLANK,
                todo.extend(all.iter_mut().rev().map(|it| &mut it.1))
                unreachable!("as it was built")
                {
                }
                }
                }
                }
                };
                };
            && let Datum::List(rows) = parts.fields.remove(k).1
            && let Datum::List(rows) = parts.fields.remove(k).1
            (_, Some(Datum::Place(at)), ..) => (*at, BlankOrigin::Written),
            (_, Some(Datum::Place(at)), Some(Datum::Item(head)), Some(Datum::Word(binder))) => {
            (binders.iter().rev()).fold(star, |t, it| self.m.out().pi(Name(0), s.terms[&it.1], t));
            (cx, t, tele) = (bound[k].1, body, rest);
            (Some(Datum::Number(_, k)), ..) => {
            .fields
            .push(("@here".into(), term(self.show_tm(met.cx, star))));
            _ => (at, BlankOrigin::Written),
            _ => f(it),
            _ => {}
            blanks,
            bound: RefCell::default(),
            Datum::Clipped(it, _) | Datum::Open(it, _) => todo.push(it),
            Datum::Entry(l) => {
            Datum::Level(k) => match handed.levels.get(*k as usize) {
            Datum::List(all) => todo.extend(all.iter_mut().rev()),
            Datum::Row(all) | Datum::Form(_, all) | Datum::No(_, _, all) => {
            Datum::Term(it.0, Vec::new())
            Datum::Term(root, binders) | Datum::Written(root, binders) => {
            each(it, &mut |it| match it {
            each(it, &mut |it| match it {
            else {
            field(row, "at"),
            field(row, "binder"),
            field(row, "head"),
            field(row, "own"),
            for row in rows {
            for row in rows {
            handed,
            if bound.get(k).is_none_or(|had| had.0 != *it) {
            if let Datum::Term(root, binders) | Datum::Written(root, binders) = it {
            let (Node::Lam(_, body), Node::Pi(ty, rest)) = (self.m.node(t), self.m.node(tele))
            let count = s.blanks.len() as u32;
            let t = self.m.rewrite(t, &mut |m, t, under| match m.node(t) {
            let t = self.m.shift(t, count);
            levels: Vec::new(),
            met,
            met.goal
            met.stands.abbrev || met.stands.unfoldable,
            met.stands.signature,
            self.back_in_context(s.handed, &s.levels, &s.blanks, t)
            self.m.out().lam(Name(0), Binder::Term, t)
            terms,
            unreachable!("its type")
            |it: &Closed| matches!(self.origin(it.blank()).what, BlankOrigin::Component { .. });
            }
            }
            }
            }
            }
            }
            }
            }
            }
            });
            });
            });
            },
            };
        &mut self,
        (cx, t)
        (parts.fields).extend(
        (parts.fields).push(("@read".into(), Datum::List(read.map(Datum::Flag).into())));
        ) {
        );
        ];
        binders: &[(String, u32)],
        for (_, it) in &mut parts.fields {
        for (_, it) in &mut parts.fields {
        for (k, it) in binders.iter().enumerate() {
        if let Some(k) = parts.fields.iter().position(|it| it.0 == "@blanks")
        if let Some(k) = parts.fields.iter().position(|it| it.0 == "@levels")
        let (at, what) = match (
        let (cx, ty) = self.beneath_its_binders(s, *ty, &[]);
        let (first, star) = (s.handed.open.len() as u32, self.mk(Node::Star));
        let (mut cx, mut bound) = (s.met.cx, s.bound.borrow_mut());
        let (star, term) = (self.mk(Node::Star), |it: antt_tree::finding::Shown| {
        let (terms, blanks) = (roots.into_iter().zip(terms).collect(), Vec::new());
        let (ty, at) = (self.eval(cx, ty), self.tree.at(s.met.e));
        let [mut t, mut tele] = [t, tele].map(|t| {
        let in_part = handed.own.iter().filter(|it| it.1.blanks.iter().any(split));
        let in_part = in_part.map(|it| Datum::Text(it.0)).collect();
        let mut note = |it: &mut Datum| {
        let mut roots = Vec::new();
        let mut s = Showing {
        let nodes = std::mem::take(&mut parts.nodes);
        let read = [
        let shown = |el: &mut Self, it: &mut Datum| match it {
        let Some(Datum::Term(ty, _)) = field(row, "ty") else {
        let split =
        let t = (binders.iter()).fold(s.terms[&root], |t, _| {
        let tele =
        let terms = self.m.terms_from(&nodes, &roots).unwrap_or_default();
        match it {
        parts
        parts.fields.push(("@call".into(), Datum::Text(met.e)));
        parts.fields.push(("@in-part".into(), Datum::List(in_part)));
        root: u32,
        s: &Showing,
        self.blank(cx, ty, at, what, Role::Unknown).1.tm
        {
        {
        }
        }
        }
        }
        }
        }
        });
        });
        });
        };
        };
        };
        };
        };
    ) -> (crate::Cx, Tm) {
    /// `root` under the binders, in the call's context with those bound.
    /// the binders beneath which a term was last shown, each with the context inside it
    /// what is shown for each of the task's own blanks
    all.iter().find(|it| it.0 == name).map(|it| &it.1)
    blanks: Vec<Tm>,
    bound: RefCell<Vec<((String, u32), crate::Cx)>>,
    fn a_blank_to_show(&mut self, s: &Showing, row: &Fields) -> Tm {
    fn beneath_its_binders(
    handed: &'p Handed,
    let mut todo = vec![it];
    levels: Vec<u32>,
    met: &'p Met,
    pub(super) fn as_told(&mut self, met: &Met, handed: &Handed, parts: &mut Parts) {
    terms: Map<u32, Tm>,
    while let Some(it) = todo.pop() {
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a tactic's refusal or note shows, as the group tells it.
/// Each datum that holds a term, the inner ones first.
fn each(it: &mut Datum, f: &mut dyn FnMut(&mut Datum)) {
fn field<'a>(all: &'a Fields, name: &str) -> Option<&'a Datum> {
impl El<'_, '_> {
struct Showing<'p> {
type Fields = [(String, Datum)];
use antt_tree::call::{Datum, Parts};
use antt_tree::finding::{BlankOrigin, Thing};
use antt_values::{Binder, Map, Name, Node, Tm};
use crate::told::sym;
use crate::wait::Role;
use crate::{Called, El};
use std::cell::RefCell;
use super::hand::Closed;
use super::{Handed, Met};
}
}
}
}
