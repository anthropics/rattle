// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a tactic's refusal or note shows, as the group tells it.

use super::hand::Closed;
use super::{Handed, Met};
use crate::told::sym;
use crate::wait::Role;
use crate::{Called, El};
use antt_tree::call::{Datum, Parts};
use antt_tree::finding::{BlankOrigin, Thing};
use antt_values::{Binder, Map, Name, Node, Tm};

use std::cell::RefCell;

type Fields = [(String, Datum)];

fn field<'a>(all: &'a Fields, name: &str) -> Option<&'a Datum> {
    all.iter().find(|it| it.0 == name).map(|it| &it.1)
}

/// Each datum that holds a term, the inner ones first.
fn each(it: &mut Datum, f: &mut dyn FnMut(&mut Datum)) {
    let mut todo = vec![it];
    while let Some(it) = todo.pop() {
        match it {
            Datum::List(all) => todo.extend(all.iter_mut().rev()),
            Datum::Row(all) | Datum::Form(_, all) | Datum::No(_, _, all) => {
                todo.extend(all.iter_mut().rev().map(|it| &mut it.1))
            }
            Datum::Clipped(it, _) | Datum::Open(it, _) => todo.push(it),
            _ => f(it),
        }
    }
}

struct Showing<'p> {
    met: &'p Met,
    handed: &'p Handed,
    terms: Map<u32, Tm>,
    /// what is shown for each of the task's own blanks
    blanks: Vec<Tm>,
    levels: Vec<u32>,
    /// the binders beneath which a term was last shown, each with the context inside it
    bound: RefCell<Vec<((String, u32), crate::Cx)>>,
}

impl El<'_, '_> {
    /// `root` under the binders, in the call's context with those bound.
    fn beneath_its_binders(
        &mut self,
        s: &Showing,
        root: u32,
        binders: &[(String, u32)],
    ) -> (crate::Cx, Tm) {
        let (first, star) = (s.handed.open.len() as u32, self.mk(Node::Star));
        let t = (binders.iter()).fold(s.terms[&root], |t, _| {
            self.m.out().lam(Name(0), Binder::Term, t)
        });
        let tele =
            (binders.iter().rev()).fold(star, |t, it| self.m.out().pi(Name(0), s.terms[&it.1], t));
        let [mut t, mut tele] = [t, tele].map(|t| {
            let count = s.blanks.len() as u32;
            let t = self.m.shift(t, count);
            let t = self.m.rewrite(t, &mut |m, t, under| match m.node(t) {
                Node::Blank(id) if id.0 >= first => {
                    Some(m.out().var(under + count - 1 - (id.0 - first)))
                }
                _ => (!m.terms.hole(t)).then_some(t),
            });
            self.back_in_context(s.handed, &s.levels, &s.blanks, t)
        });
        let (mut cx, mut bound) = (s.met.cx, s.bound.borrow_mut());
        for (k, it) in binders.iter().enumerate() {
            let (Node::Lam(_, body), Node::Pi(ty, rest)) = (self.m.node(t), self.m.node(tele))
            else {
                unreachable!("as it was built")
            };
            if bound.get(k).is_none_or(|had| had.0 != *it) {
                let (name, ty) = (self.m.name(&it.0), self.eval(cx, ty));
                bound.truncate(k);
                bound.push((it.clone(), self.bind(cx, Called::Hint(name), ty).0));
            }
            (cx, t, tele) = (bound[k].1, body, rest);
        }
        (cx, t)
    }

    fn a_blank_to_show(&mut self, s: &Showing, row: &Fields) -> Tm {
        let Some(Datum::Term(ty, _)) = field(row, "ty") else {
            unreachable!("its type")
        };
        let (cx, ty) = self.beneath_its_binders(s, *ty, &[]);
        let (ty, at) = (self.eval(cx, ty), self.tree.at(s.met.e));
        let (at, what) = match (
            field(row, "own"),
            field(row, "at"),
            field(row, "head"),
            field(row, "binder"),
        ) {
            (Some(Datum::Number(_, k)), ..) => {
                let its = self.origin(s.handed.numbered(*k as u32).blank());
                (its.at, its.what)
            }
            (_, Some(Datum::Place(at)), Some(Datum::Item(head)), Some(Datum::Word(binder))) => {
                let (head, binder, by_result) =
                    (Thing::Item(*head), sym(self.m.name(binder)), false);
                let binder = match field(row, "instance") {
                    Some(Datum::Flag(true)) => Thing::Instance(binder),
                    _ => Thing::Implicit(binder),
                };
                (
                    *at,
                    BlankOrigin::Implicit {
                        head,
                        binder,
                        by_result,
                    },
