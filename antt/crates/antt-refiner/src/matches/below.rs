// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derived definitions, and what is admitted or made once.

use super::tm::E;
use super::{Judge, K, SortId, T, V};
use crate::El;
use antt_matches::sem::*;
use antt_matches::stop::Stopped;
use antt_tree::ids;
use antt_values::{Binder, ConId, DefId, Held, Level, Levels, Node, Val};

#[derive(Default)]
pub struct State {
    /// closed terms, by what they are for
    made: Vec<((u8, ConId, Levels, Held), antt_values::Tm)>,
    /// what the compiled terms compute through: a question has these unfolded first
    pub first: Vec<DefId>,
}

impl State {
    fn computes_through(&mut self, d: DefId) {
        if !self.first.contains(&d) {
            self.first.push(d);
        }
    }

    pub fn mark(&self) -> usize {
        self.made.len()
    }

    pub fn back_to(&mut self, mark: usize) {
        self.made.truncate(mark);
    }
}

impl El<'_, '_> {
    pub fn wire_con(&self, c: ConId) -> ids::Con {
        let it = self.m.con_ref(c);
        let (data, con) = (self.m.outer_id(it.data.0).1, it.at);
        ids::Con { data, con }
    }
}

impl Judge<'_, '_, '_> {
    pub fn derived_tm(&mut self, s: SortId, which: Derived<K>, lv: &[Level]) -> Ask<T> {
        self.going()?;
        let row = self.el.looks.derived(antt_tree::ids::Sort {
            data: self.el.m.outer_id(s.0.0).1,
            sort: s.1,
        });
        let con = |c: ConId| self.el.m.con_ref(c).at;
        let found = row.and_then(|row| match which {
            Derived::NoConfusion => row.no_confusion_fn,
            Derived::NoConfusionAt(_) => row.diag.and(row.no_confusion_fn),
            Derived::Ap(c) => row.ap.iter().find(|it| it.0 == con(c)).map(|it| it.1),
            Derived::Below => row.below_ty,
            Derived::RecBelow => row.rec,
        });
        let (Some(row), Some(d)) = (row, found) else {
            return self.stop(Stopped::rests_on(s, which));
        };
        let d = self.el.m.def_id(d);
        Ok(match which {
            Derived::Ap(_) => self.written_out(d, lv, None),
            Derived::NoConfusionAt(c) => {
                let (refl, diag) = (self.refl(), row.diag.expect("looked for"));
                let refl = self.emit(refl, 0);
                let (k, all) = (self.el.mk(Node::Var(0)), self.con_decl(c).fields.len() + 1);
                let body = self.el.mk(Node::App(k, &vec![refl; all]));
                let k = self.el.m.name("k");
                let (diag, body) = (
                    self.el.m.def_id(diag),
                    self.el.m.out().lam(k, Binder::Term, body),
                );
                self.written_out(d, lv, Some((diag, body)))
            }
            _ => {
                let beside = [row.rec, row.below, row.no_confusion, row.diag, row.belows];
                for by in beside.into_iter().flatten() {
                    let by = self.el.m.def_id(by);
                    self.el.matches.below.computes_through(by);
                }
                let lv = self.levels(lv);
                self.constant(Node::Def(d, lv))
            }
        })
    }
