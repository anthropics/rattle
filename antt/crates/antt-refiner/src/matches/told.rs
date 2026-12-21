// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal of the compiler's, handed on whole to whoever words it.

use super::{At, Judge, K, SortId, V, X};
use crate::Cx;
use crate::wait::On;
use antt_matches::judge::map::{Map, Taken};
use antt_matches::sem::Leaf;
use antt_matches::state::{CubeOrigin, Label, Nodes, Parts, Slot};
use antt_matches::text::{Clause, Form, Function, Named, Pat, Plicity};
use antt_matches::why::Why;
use antt_tree::Finding;
use antt_tree::finding::of_match::{self, Case, Handed, Refused};
use antt_tree::finding::{Aside, Held, Kind, Matter, Meta, Shown, ShownLevel, Sym};
use antt_tree::ids::{Con, Sort};
use antt_tree::syntax::Tm as Text;
use antt_values::{ConId, Level, Name, RecId, Val};

/// Past this weight of their terms a refusal tells its first few missing cases alone, as far as these are light.
const MOST_SHOWN: usize = 1 << 25;
const A_FEW: usize = 16;

#[derive(Default)]
pub struct State {
    pub in_a_trial: bool,
    /// the function whose call is being served
    pub serving: Option<u32>,
    /// the nodes above the refusal, and the levels of the hypotheses there
    pub above: Option<(Nodes<K>, Vec<u32>)>,
    pub in_a_copy: bool,
    missing: Vec<Case>,
    unlisted: Option<u32>,
    light: usize,
    weight: usize,
    empty: Vec<X>,
    holds: Vec<Held>,
}

struct Handing<'x, 'j, 'a, 'h> {
    j: &'x mut Judge<'j, 'a, 'h>,
    here: Cx,
}

impl Handing<'_, '_, '_, '_> {
    fn shown(&mut self, v: Val) -> Shown {
        let (top, v) = (self.j.el.matches.store.top, self.j.as_a_value(v));
        let it = self.j.el.show_below(self.here, v, top);
        self.j.told.holds.push(Held::Shown(it));
        it
    }
}

impl Map<K, Handed> for Handing<'_, '_, '_, '_> {
    fn v(&mut self, it: &V) -> Shown {
        self.shown(it.val)
    }
    fn cof(&mut self, it: &Val) -> Shown {
        self.shown(*it)
    }
    fn sort(&mut self, &(data, sort): &SortId) -> Sort {
        let data = self.j.el.m.outer_id(data.0).1;
        Sort { data, sort }
    }
    fn con(&mut self, it: &ConId) -> Con {
        let it = self.j.el.m.con_ref(*it);
        let (data, con) = (self.j.el.m.outer_id(it.data.0).1, it.at);
        Con { data, con }
    }
    fn record(&mut self, it: &RecId) -> u32 {
        self.j.el.m.outer_id(it.0).1
    }
    fn field(&mut self, it: &Name) -> Sym {
        let it = crate::told::sym(*it);
        self.j.told.holds.push(Held::Sym(it));
        it
    }
    fn meta(&mut self, it: &On) -> Meta {
        crate::told::meta(*it)
    }
    fn at(&mut self, it: &At) -> At {
        *it
    }
    fn lv(&mut self, it: &Level) -> ShownLevel {
        self.j.el.show_level(*it)
    }
    fn var(&mut self, it: &X) -> u32 {
        self.j.bound(*it).level
    }
    fn limit(&mut self, _: &()) {}
    fn kernel(&mut self, _: &()) {}
}

impl Judge<'_, '_, '_> {
    fn case(&mut self, taken: &Taken<K>, here: Cx) -> Case {
        let empty = std::mem::take(&mut self.told.empty);
        let above = self
            .told
            .above
            .take()
            .filter(|_| self.el.tells_without_hovers());
        let calls = above.and_then(|(nodes, all)| self.given_as_calls(here, &nodes, taken.at, all));
        let calls = calls.map(|it| it.map(|t| self.el.show_tm(here, t)));
        let pairs = calls.iter().flat_map(|it| &it.pairs).flat_map(|it| it.0);
        self.told.holds.extend(pairs.map(Held::Shown));
        let mut by = Handing { j: self, here };
        Case {
            calls,
            taken: taken.mapped(&mut by),
            here: by.shown(Val::STAR),
            empty: empty.iter().map(|x| by.var(x)).collect(),
        }
    }

    pub fn out_of_a_leaf(&mut self, no: Finding, leaf: &Leaf<K>) -> Finding {
        if no.is_declined() || no.kind() == Kind::Scope {
            return no;
        }
        self.told.in_a_copy = !leaf.covers.is_empty();
        let subject = self.text.subject.map(|it| it.0);
        let Some((x, crate::Named::Level(level))) =
            subject.and_then(|x| Some((x, self.el.named(self.text.outer, x)?)))
        else {
            return no;
        };
        let (goal, index) = (
            self.el.quote(self.cx, leaf.against.val),
            self.cx.index(level),
        );
        match self.el.m.terms.mentions(goal, index, index + 1) {
            true => no.aside(Aside::GoalNamesTheSubject(x)),
            false => no,
        }
    }

    pub fn in_its_case(&mut self, no: Finding, taken: &Taken<K>, here: Cx) -> Finding {
        if std::mem::take(&mut self.told.in_a_copy)
            && let Matter::OfAMatch {
                whole: Some(case), ..
            } = &self.handed_on(taken, here).matter
        {
            return no.aside(Aside::InACopy(case.clone()));
        }
        no
    }
