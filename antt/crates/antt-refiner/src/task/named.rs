// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The large term of a call in a clause becomes a definition, so that the check of the clause compares arguments (s4 §4.13).

use crate::{Called, Cx, El, Named, Res};
use antt_tree::made::Role;
use antt_tree::syntax::TmId;
use antt_values::{At, Entry, Map, Name, Node, Open, Tm, Val};
use std::ops::Range;

/// From so many nodes on.
const LARGE: u64 = if cfg!(antt_all_shared) { 4 } else { 128 };

/// A recursive call in the text of a tactic's call: the values among which it stands (`DEAD`: it is gone), its term, its type, and whether it is in a form.
pub type Served = (Val, Tm, Val, bool);

impl El<'_, '_> {
    /// The text beneath is the body of a clause that is checked; `hypotheses`: the levels that the check does not have.
    pub fn in_a_checked_clause(&mut self, cx: Cx, mut hypotheses: Vec<u32>) -> Cx {
        if self.tree.calls() == 0 {
            return cx;
        }
        if let Some(outer) = self.standing(cx).clause.checked_sub(1) {
            hypotheses.extend(&self.tasks.clauses[outer as usize]);
        }
        self.tasks.clauses.push(hypotheses);
        let clause = self.tasks.clauses.len() as u32;
        self.with_standing(cx, |it| it.clause = clause)
    }

    /// The check of the clause does not read the text beneath.
    pub fn outside_the_clause(&mut self, cx: Cx) -> Cx {
        match self.standing(cx).clause {
            0 => cx,
            _ => self.with_standing(cx, |it| it.clause = 0),
        }
    }

    /// The context of a call's text. Inside an entry it is part of that entry's text, and no entry itself.
    pub(super) fn inside_a_call(&mut self, cx: Cx) -> Cx {
        let mut here = self.standing(cx);
        if here.outermost != 0 && here.entry == 0 {
            return cx;
        }
        if here.entry != 0 {
            self.tasks.entries.push((here.entry, false, 0, 0));
            here.entry = self.tasks.entries.len() as u32;
        }
        if here.outermost == 0 {
            here.outermost = cx.depth() + 1;
        }
        self.with_standing(cx, |it| *it = here)
    }

    /// The arguments of a recursive call under no binder of an outermost call's text stay outside the definition.
    pub fn outside_a_name(&mut self, cx: Cx) -> Cx {
        match self.standing(cx).outermost == cx.depth() + 1 {
            true => self.with_standing(cx, |it| it.outermost = 0),
            false => cx,
        }
    }

    pub fn in_an_entry(&self, cx: Cx) -> bool {
        self.standing(cx).entry != 0
    }

    pub fn in_a_row(&self, cx: Cx) -> bool {
        self.standing(cx).lists != 0
    }

    pub fn a_call_is_served(&mut self, cx: Cx, out: Tm, ty: Val) {
        if self.standing(cx).outermost != 0 {
            let leaf = self.serving(cx).map_or(cx, |it| it.leaf);
            let in_a_form = self.ambient(leaf).unfolded != self.ambient(cx).unfolded;
            (self.tasks.served).push((cx.k.env.list, out, ty, in_a_form))
        }
    }

    /// Of these, those that stand here, each once and with nothing open in it.
    pub(super) fn served_at(
        &mut self,
        cx: Cx,
        these: impl Iterator<Item = usize>,
    ) -> Vec<(Tm, Val)> {
        let mut all = Vec::<(Tm, Val)>::new();
        for k in these {
            let Some(&(among, call, ty, _)) = self.tasks.served.get(k) else {
                break;
            };
            if among == cx.k.env.list && self.m.open_in(ty) == Open::Nothing {
                let call = self.m.zonk(cx.k, call);
                let new = !self.m.terms.hole(call) && all.iter().all(|it| it.0 != call);
                all.extend(new.then_some((call, ty)));
            }
        }
        all
    }

    /// Which of the calls the term is, under so many more variables.
    pub(super) fn which_call(&mut self, calls: &[Tm], t: Tm, under: u32) -> Option<usize> {
        let form = |t| (self.m.terms.tag(t), self.m.terms.weight(t));
        let alike = Vec::from_iter((0..calls.len()).filter(|&k| form(calls[k]) == form(t)));
        alike
            .into_iter()
            .find(|&k| self.m.shift(calls[k], under) == t)
    }

    fn nodes(&mut self, t: Tm, done: &mut Map<Tm, u64>) -> u64 {
        if let Some(&known) = done.get(&t) {
            return known;
        }
        self.m.deeper();
        let own = match self.m.node(t) {
            Node::Both(served, _) => return self.nodes(served, done),
            Node::App(_, args) => args.len() as u64,
            _ => 1,
        };
        let kids = self.m.terms.children(t).iter();
        let all = kids.fold(own, |n, &c| n.saturating_add(self.nodes(c, done)));
        done.insert(t, all);
        all
    }

    /// The term under one more variable for each of `calls`, which stands where that call stood.
    fn over_calls(&mut self, calls: &[Tm], t: Tm, under: u32, done: &mut Map<(Tm, u32), Tm>) -> Tm {
        if self.m.terms.loose(t) <= under {
            return t;
        }
        if let Some(&known) = done.get(&(t, under)) {
            return known;
        }
        self.m.deeper();
        assert!(!self.m.terms.rooted(t), "no blank shares what is moved");
        let count = calls.len() as u32;
        assert!(!self.m.terms.hole(t));
        let new = match (self.which_call(calls, t, under), self.m.terms.var(t)) {
            (Some(k), _) => self.mk(Node::Var(under + count - 1 - k as u32)),
            (None, Some(x)) => self.mk(Node::Var(x + count)),
            _ => {
                let kids = self.m.terms.kids(t);
                let kids = kids.map(|(c, k)| self.over_calls(calls, c, under + k, done));
                let kids = Vec::from_iter(kids);
                self.m.out().remake(t, &kids)
