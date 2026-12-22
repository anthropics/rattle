

















                    .is_some_and(|x| terms.mentions(over, x, x + 1))
                    .next()
                    arguments.push(l);
                    values.push((l, self.hypothesis_of(value, l)));
                all.extend(new.then_some((call, ty)));
                break;
                head.map(|x| depth - 1 - x)
                if names(self, value, l, &apart) || names(self, value, l, &arguments) {
                let (outer, value) = (self.m.outer(cx.k, l), self.m.value_at(cx.k, l));
                let call = self.m.zonk(cx.k, call);
                let head = self.m.terms.var(self.m.terms.head_of(served));
                let kids = kids.map(|(c, k)| self.over_calls(calls, c, under + k, done));
                let kids = self.m.terms.kids(t);
                let kids = Vec::from_iter(kids);
                let new = !self.m.terms.hole(call) && all.iter().all(|it| it.0 != call);
                let value = self.m.quote(outer, value);
                places
                self.m.out().remake(t, &kids)
                }
            &[],
            &[goal, body],
            &symbols,
            &|l| arguments.contains(&l),
            (all.iter()).any(|&l| l < depth && el.m.terms.mentions(t, depth - 1 - l, depth - l))
            (false, computed),
            (None, Some(x)) => self.mk(Node::Var(x + count)),
            (self.tasks.served).push((cx.k.env.list, out, ty, in_a_form))
            (Some(_), Named::Level(l), _) => Some(l),
            (Some(k), _) => self.mk(Node::Var(under + count - 1 - k as u32)),
            .find(|&k| self.m.shift(calls[k], under) == t)
            .free_in(body)
            .into_iter()
            .into_iter()
            .map(|x| self.mk(Node::Var(x)));
            0 => cx,
            0 => whole,
            _ => 1,
            _ => None,
            _ => None,
            _ => self.over_calls(&calls, whole, 0, &mut Map::default()),
            _ => self.with_standing(cx, |it| it.clause = 0),
            _ => {
            calls.push(call);
            false => cx,
            here.entry = self.tasks.entries.len() as u32;
            here.outermost = cx.depth() + 1;
            hypotheses.extend(&self.tasks.clauses[outer as usize]);
            if among == cx.k.env.list && self.m.open_in(ty) == Open::Nothing {
            if self.m.entry_at(cx.k, l) == Entry::Let {
            inner = self.bind(inner, Called::Hint(result), ty).0;
            inner = self.m.assume(inner, ty).0;
            inner,
            let all = Vec::from_iter(served.iter().map(|it| it.0));
            let in_a_form = self.ambient(leaf).unfolded != self.ambient(cx).unfolded;
            let leaf = self.serving(cx).map_or(cx, |it| it.leaf);
            let mut places = (0..all.len() as u32).rev();
            let over = self.over_calls(&all, whole, 0, &mut Map::default());
            let Some(&(among, call, ty, _)) = self.tasks.served.get(k) else {
            let terms = self.m.terms;
            let ty = self.later(cx, both[1]);
            lets.push(both.map(|tm| self.m.weaken(At { tm, cx: cx.k }, inner)));
            Node::App(_, args) => args.len() as u64,
            Node::Both(served, _) => return self.nodes(served, done),
            Node::Both(served, _) => {
            return cx;
            return cx;
            return known;
            return known;
            return Ok(tm);
            return Ok(tm);
            return Ok(tm);
            return Ok(tm);
            return Ok(tm);
            return Ok(tm);
            return t;
            self.tasks.entries.push((here.entry, false, 0, 0));
            served.retain(|_| {
            true => self.with_standing(cx, |it| it.outermost = 0),
            types.push(self.quote(cx, ty));
            values.push((inner.depth(), self.hypothesis_of(call, n)));
            }
            }
            }
            }
            });
            };
        &mut self,
        &mut self,
        &mut self,
        (lets.into_iter().rev()).fold(body, |t, [tm, ty]| self.m.out().let_in(x, ty, tm, t))
        ) else {
        // (unless each is another hypothesis, the term may need the value of what has become an argument)
        alike
        all
        all
        all: &[[Tm; 2]],
        apart.retain(|l| !written.contains(l));
        assert!(!self.m.terms.hole(t));
        assert!(!self.m.terms.rooted(t), "no blank shares what is moved");
        body: Tm,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        done.insert((t, under), new);
        done.insert(t, all);
        e: TmId,
        for (call, ty) in served {
        for both in all {
        for k in these {
        for l in apart.iter().min().map_or(n, |&l| l)..n {
        if !served.is_empty() {
        if c.args.len() == symbols.len() || needs {
        if here.clause == 0 || apart || self.sketch || self.is_in_a_type(cx) {
        if here.entry != 0 {
        if here.outermost != 0 && here.entry == 0 {
        if here.outermost == 0 {
        if let Some(&known) = done.get(&(t, under)) {
        if let Some(&known) = done.get(&t) {
        if let Some(outer) = self.standing(cx).clause.checked_sub(1) {
        if names(self, goal, n, &apart) {
        if open != [Open::Nothing; 2] || self.nodes(whole, &mut counted) < LARGE {
        if self.m.terms.loose(t) <= under {
        if self.nodes(body, &mut counted) < LARGE.max(ty.saturating_add(binders)) {
        if self.standing(cx).outermost != 0 {
        if self.tree.calls() == 0 {
        inside: bool,
        let (ambient, here, n) = (self.ambient(cx), self.standing(cx), cx.depth());
        let (free, head) = (Vec::from_iter(free), self.mk(Node::Star));
        let (goal, at) = (self.weaken(goal, cx, inner), self.tree.at(e));
        let (mut arguments, mut values) = (Vec::new(), Vec::new());
        let (mut inner, mut calls, mut types) = (cx, Vec::new(), Vec::new());
        let (mut inner, mut lets) = (cx.k, Vec::new());
        let (tm, cx) = (body, if inside { inner } else { cx.k });
        let (whole, goal) = (self.m.zonk(cx.k, tm), self.quote(cx, ty));
        let [ty, binders] = around.map(|t| self.nodes(t, &mut counted));
        let again = |(k, it): (usize, &Option<u32>)| it.is_none() || values[..k].contains(it);
        let alike = Vec::from_iter((0..calls.len()).filter(|&k| form(calls[k]) == form(t)));
        let all = kids.fold(own, |n, &c| n.saturating_add(self.nodes(c, done)));
        let all = Vec::from_iter(calls.into_iter().zip(types).map(<[Tm; 2]>::from));
        let apart = here.outermost != 0 || ambient.declared_type || ambient.assumed != 0;
        let around = [self.over(&c, goal, false), self.over(&c, spine, true)];
        let body = match count {
        let body = self.m.weaken(At { tm, cx }, inner);
        let call = self.put_closed(&c, Role::Call, &name, at)?;
        let clause = self.tasks.clauses.len() as u32;
        let computed = self.infers_by_value(cx) && self.group_holds(crate::text::UNFOLD);
        let count = calls.len() as u32;
        let count = calls.len() as u32;
        let form = |t| (self.m.terms.tag(t), self.m.terms.weight(t));
        let free = self
        let kids = self.m.terms.children(t).iter();
        let mut all = Vec::<(Tm, Val)>::new();
        let mut apart = self.tasks.clauses[here.clause as usize - 1].clone();
        let mut counted = Map::default();
        let mut here = self.standing(cx);
        let mut served = self.served_at(cx, served.into_iter().flatten());
        let name = self.name_of_a_call();
        let names = |el: &Self, t, depth: u32, all: &[u32]| {
        let needs = apart.iter().any(|&l| c.keeps(l)) || values.iter().enumerate().any(again);
        let new = match (self.which_call(calls, t, under), self.m.terms.var(t)) {
        let Ok(c) = self.closing_with(
        let open = [whole, goal].map(|t| self.m.open_in_term(t));
        let own = match self.m.node(t) {
        let result = self.m.name("result");
        let spine = self.m.out().app(head, &free);
        let symbols = self.symbols(cx);
        let values = Vec::from_iter(values.into_iter().filter(|it| c.keeps(it.0)).map(|it| it.1));
        let written = Vec::from_iter(self.names_of(cx).filter_map(written));
        let written = |it: (Option<_>, Named, _)| match it {
        match self.m.node(t) {
        match self.standing(cx).clause {
        match self.standing(cx).outermost == cx.depth() + 1 {
        new
        Ok(self.under_lets(cx, result, &all, true, call))
        self.m.deeper();
        self.m.deeper();
        self.standing(cx).entry != 0
        self.standing(cx).lists != 0
        self.tasks.clauses.push(hypotheses);
        self.with_standing(cx, |it| *it = here)
        self.with_standing(cx, |it| it.clause = clause)
        served: [Range<usize>; 2],
        these: impl Iterator<Item = usize>,
        tm: Tm,
        ty: Val,
        x: Name,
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
        };
        };
        };
        };
        };
        };
    ) -> Res<Tm> {
    ) -> Tm {
    ) -> Vec<(Tm, Val)> {
    /// `body` under a `let` for each of these terms with their types. They stand in `cx`, and so does the body unless it is `inside`.
    /// Of these, those that stand here, each once and with nothing open in it.
    /// The arguments of a recursive call under no binder of an outermost call's text stay outside the definition.
    /// The check of the clause does not read the text beneath.
    /// The context of a call's text. Inside an entry it is part of that entry's text, and no entry itself.
    /// The level of the variable at whose arguments a term of this depth serves a call.
    /// The term of the call `e`, or its name. `served`: the recursive calls in its text.
    /// The term under one more variable for each of `calls`, which stands where that call stood.
    /// The text beneath is the body of a clause that is checked; `hypotheses`: the levels that the check does not have.
    /// Which of the calls the term is, under so many more variables.
    fn hypothesis_of(&self, t: Tm, depth: u32) -> Option<u32> {
    fn nodes(&mut self, t: Tm, done: &mut Map<Tm, u64>) -> u64 {
    fn over_calls(&mut self, calls: &[Tm], t: Tm, under: u32, done: &mut Map<(Tm, u32), Tm>) -> Tm {
    pub fn a_call_is_served(&mut self, cx: Cx, out: Tm, ty: Val) {
    pub fn in_a_checked_clause(&mut self, cx: Cx, mut hypotheses: Vec<u32>) -> Cx {
    pub fn in_a_row(&self, cx: Cx) -> bool {
    pub fn in_an_entry(&self, cx: Cx) -> bool {
    pub fn outside_a_name(&mut self, cx: Cx) -> Cx {
    pub fn outside_the_clause(&mut self, cx: Cx) -> Cx {
    pub(super) fn inside_a_call(&mut self, cx: Cx) -> Cx {
    pub(super) fn named_if_large(
    pub(super) fn served_at(
    pub(super) fn under_lets(
    pub(super) fn which_call(&mut self, calls: &[Tm], t: Tm, under: u32) -> Option<usize> {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The large term of a call in a clause becomes a definition, so that the check of the clause compares arguments (s4 §4.13).
/// A recursive call in the text of a tactic's call: the values among which it stands (`DEAD`: it is gone), its term, its type, and whether it is in a form.
/// From so many nodes on.
const LARGE: u64 = if cfg!(antt_all_shared) { 4 } else { 128 };
impl El<'_, '_> {
pub type Served = (Val, Tm, Val, bool);
use antt_tree::made::Role;
use antt_tree::syntax::TmId;
use antt_values::{At, Entry, Map, Name, Node, Open, Tm, Val};
use crate::{Called, Cx, El, Named, Res};
use std::ops::Range;
}
