// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The second reading of a body (s6 §6.8): in the context of the clause's statement (clauses.rs), or else where its leaf read it, and
//! then it must meet the first. Calls, `where` functions and subjects are read here; tactics' terms, inner forms and constants are the
//! first's.

use super::clauses::Whose;
use super::drive::Written as Clause;
use super::pats::pat_var;
use crate::drive::at_a_limit;
use crate::text::UNFOLD;
use crate::unify::Compared;
use crate::wait::{Ends, Late, Mark, On, Role, Site, Speaks, Until};
use crate::{Cx, El, Goal, Named, Out, Res};
use antt_tree::finding::{Kind, NotYetSupported, Thing};
use antt_tree::syntax::{DeclId, DeclKind, Tm as Written, TmId};
use antt_tree::{Finding, Place};
use antt_values::data::spine;
use antt_values::hash::{Map, Set};
use antt_values::{Entry, Machine, Node, Open, Tag, Tm, Val, View};
use std::rc::Rc;

/// The work for which the values of `let`s are written out to be compared.
const SMALL: u64 = 1 << 14;

/// A numeral that no text writes, since its last digit is zero.
fn a_name(m: &mut Machine, kind: u32, number: u32) -> Tm {
    m.out().mk(Node::Big(&[number, kind, u32::MAX, 0]))
}

#[derive(Clone, Copy)]
enum Text {
    Body(Whose),
    /// a form outside all clauses, at its goal: its subject and motives are read again
    Form(TmId, Val),
}

pub struct First {
    number: usize,
    text: Text,
    leaf: u32,
    cx: Cx,
    at: Place,
    body: Tm,
}

#[derive(Default)]
pub struct State {
    first: Vec<First>,
    made: usize,
    /// the leaves whose bodies have been read in their statements' contexts
    pub apart: Set<u32>,
    /// by leaf: the leaf around it; where the body was read, and against what
    read_in: Vec<(u32, Option<(Cx, Goal)>)>,
    /// what a call, a form or a constant became at a leaf
    became: Map<(u32, TmId), Vec<(Cx, Tm, Val)>>,
    /// the calls in types that were made beside what may differ
    choose: Set<TmId>,
    /// what a tactic has made of such a call, without the texts that are checked in place
    made_of: Map<TmId, Vec<(Cx, Tm)>>,
    /// those texts
    rests: Map<TmId, Vec<TmId>>,
    /// the forms whose subjects and motives have been read again, with their first terms
    met: Set<(TmId, Tm)>,
    /// whether the type of a group served its later names, if it did not at first
    groups: Map<(u32, TmId), Vec<(Cx, bool)>>,
    /// `where` functions as their clauses were checked: context, term, type
    lifted: Map<(u32, DeclId), Vec<(Cx, [Tm; 2])>>,
    /// what `became`, `made_of`, `groups` and `lifted` have been given, in order
    kept: Vec<(usize, Kept)>,
}

#[derive(Clone, Copy)]
enum Kept {
    Became((u32, TmId)),
    Group((u32, TmId)),
    MadeOf(TmId),
    Lifted((u32, DeclId)),
}

impl State {
    pub fn mark(&self) -> usize {
        self.made
    }

    pub fn is_empty(&self) -> bool {
        self.first.is_empty()
    }

    pub fn back_to(&mut self, mark: usize) {
        while self.first.pop_if(|it| it.number >= mark).is_some() {}
        while let Some((_, it)) = self.kept.pop_if(|it| it.0 >= mark) {
            match it {
                Kept::Became(key) => _ = self.became.get_mut(&key).map(Vec::pop),
                Kept::Group(key) => _ = self.groups.get_mut(&key).map(Vec::pop),
                Kept::MadeOf(key) => _ = self.made_of.get_mut(&key).map(Vec::pop),
                Kept::Lifted(key) => _ = self.lifted.get_mut(&key).map(Vec::pop),
            }
        }
    }

    fn keeps(&mut self, it: Kept) {
        self.kept.push((self.made, it));
        self.made += 1;
    }

    fn note(&mut self, text: Text, (leaf, cx): (u32, Cx), at: Place, body: Tm) {
        let number = self.made;
        self.first.push(First {
            number,
            text,
            leaf,
            cx,
            at,
            body,
        });
        self.made += 1;
    }
}

impl El<'_, '_> {
    pub fn a_new_leaf(&mut self, cx: Cx) -> Cx {
        let around = self.ambient(cx).leaf;
        (self.matches.again.read_in).push((around, None));
        let leaf = self.matches.again.read_in.len() as u32;
        self.with_ambient(cx, |it| it.leaf = leaf)
    }

    pub fn reads_the_body(&mut self, cx: Cx, goal: Goal) {
        let leaf = self.ambient(cx).leaf;
        self.matches.again.read_in[leaf as usize - 1].1 = Some((cx, goal));
    }

    pub fn where_it_was_read(&self, leaf: Cx) -> Option<(Cx, Goal)> {
        self.matches.again.read_in[self.ambient(leaf).leaf as usize - 1].1
    }

    /// `body`: as it goes into the term.
    pub fn note_the_reading(&mut self, cx: Cx, clause: Clause, body: Tm) {
        let (leaf, at) = (self.ambient(cx).leaf, clause.at);
        if let Some(whose) = clause
            .whose
            .filter(|_| !self.sketch && !self.reads_blanks(cx))
        {
            self.matches
                .again
                .note(Text::Body(whose), (leaf, cx), at, body);
        }
    }

    pub fn became_at_a_leaf(&mut self, cx: Cx, e: TmId, tm: Tm, ty: Val) {
        let (here, state) = (self.ambient(cx), &mut self.matches.again);
        // (a signature stands also beside a body with holes)
        let unchecked = self.sketch && !here.declared_type;
        if let (leaf, false) = (here.leaf, unchecked || here.second) {
            state
                .became
                .entry((leaf, e))
                .or_default()
                .push((cx, tm, ty));
            state.keeps(Kept::Became((leaf, e)));
            let in_a_body = leaf > 0 && state.read_in[leaf as usize - 1].1.is_some();
            if !in_a_body
                && !self.sketch
                && matches!(
                    self.tree[e],
                    Written::Elim {
                        subject: Some(_),
                        ..
                    }
                )
            {
                state.note(Text::Form(e, ty), (leaf, cx), self.tree.at(e), tm);
            }
        }
    }

    /// A call in a type gives one term, by the names of the text, each time it is read, unless each reading went by a
    /// closed goal alone (s4 §4.13).
    pub fn calls_in_types_agree(&mut self) -> Res {
        let (tree, state) = (self.tree, &mut self.matches.again);
        let mut work = state.choose.sorted();
        while let Some(e) = work.pop() {
            for &rest in state.rests.get(&e).into_iter().flatten() {
                tree.walk(rest, |t| {
                    let call = matches!(tree[t], Written::Call(_));
                    work.extend((call && state.choose.insert(t)).then_some(t));
                    !call
                });
            }
        }
        let (chosen, mut whole) = (
            std::mem::take(&mut state.choose),
            Map::<_, Vec<_>>::default(),
        );
        for (&(_, e), all) in state
            .became
            .sorted()
            .into_iter()
            .filter(|_| !chosen.is_empty())
        {
            (whole.entry(e).or_default()).extend(all.iter().map(|it| (it.0, it.1)));
        }
        for e in chosen.sorted() {
            let made = self.matches.again.made_of.get(&e).or(whole.get(&e));
            let Some(all) = made.filter(|it| it.len() > 1).cloned() else {
                continue;
            };
            let lists = all.iter().map(|it| it.0.k.env.list);
            let shared = lists.reduce(|a, b| self.m.common(a, b));
            let shared = shared.map_or(0, |it| self.m.count(it));
            let differ = (0..3).all(|how| {
                let all = Vec::from_iter(all.iter().map(|&it| self.by_names(it, shared, how)));
                all.windows(2).any(|it| it[0].is_none() || it[0] != it[1])
            });
            if let (Written::Call(call), true) = (self.tree[e], differ && self.calls_a_tactic(e)) {
                let tactic = Thing::Item(self.tree[call].tactic);
                return Err(
                    NotYetSupported::CallInATypeGivesTwoTerms { tactic }.at(self.tree.at(e))
                );
            }
        }
        Ok(())
    }

    /// The term with a number for each variable that all readings give it: as it stands (0), with the values of `let`s for their names
    /// (1), or with names for such values (2).
    fn by_names(&mut self, (cx, tm): (Cx, Tm), shared: u32, how: u8) -> Option<Tm> {
        let names = Vec::from_iter(self.names_of(cx).map(|it| (it.0, it.1.entry(self.m.terms))));
        let read = (self.ambient(cx).leaf as usize).checked_sub(1);
        let read = read.and_then(|k| self.matches.again.read_in[k].1);
        let (body, vars) = (read.map_or(0, |it| it.0.depth()), self.tree.vars() as u32);
        let name = |l| match names.iter().find(|it| it.1 == Some(l)) {
            _ if l < shared => Some(l),
            Some(&(Some(x), _)) => Some(shared + pat_var(x).0),
            _ => Some(shared + vars + l.checked_sub(body)?),
        };
        let (tm, terms) = (self.m.zonk(cx.k, tm), self.m.terms);
        let functions = Vec::from_iter(self.functions_around(cx).iter().map(|it| it.1));
        let tm = self.one_side(tm, cx.depth(), &functions, true);
        // (a `where` function is one name, less what each copy passes to it)
        let helpers = self
            .helpers()
            .iter()
            .map(|it| (spine(terms, it.1.tm), it.1.decl));
        let helpers = Vec::from_iter(helpers.filter(|it| terms.def(it.0.0).is_some()));
        let tm = self.with_names_of(tm, &helpers);
        let put = |m: &mut Machine, l| Some(m.out().var(name(l)?));
        let bare = if how == 0 {
            tm
        } else {
            self.bare_if_small(cx, tm)
        };
        if how < 2 {
            return self.m.moved_off(bare, cx.depth(), &put);
        }
        let mut lets = Vec::new();
        let is_let = |&l: &u32| self.m.entry_at(cx.k, l) == Entry::Let;
        for l in Vec::from_iter((shared..cx.depth()).filter(is_let)) {
            let x = self.m.out().var(cx.index(l));
            lets.push((self.bare_if_small(cx, x), x));
        }
        for (x, named, _) in Vec::from_iter(self.names_of(cx)) {
            if let (Some(x), Named::Term { tm, depth, .. }) = (x, named) {
                let tm = self.m.shift(tm, cx.depth() - depth);
                let name = a_name(self.m, 0, pat_var(x).0);
                lets.push((self.bare_if_small(cx, tm), name));
            }
        }
        let named = self.m.rewrite(bare, &mut |m, t, under| {
            let is = |m: &mut Machine, it: &(Tm, Tm)| m.shift(it.0, under) == t;
            let x = lets.iter().rev().find(|it| is(m, it))?.1;
            Some(m.shift(x, under))
        });
        self.m.moved_off(named, cx.depth(), &put)
    }

    fn bare_if_small(&mut self, cx: Cx, t: Tm) -> Tm {
        (self.m.within(SMALL, |m| m.without_lets(cx.k, t))).unwrap_or(t)
    }

    fn with_names_of(&mut self, t: Tm, helpers: &[((Tm, Vec<Tm>), DeclId)]) -> Tm {
        fn named(m: &mut Machine, t: Tm, helpers: &[((Tm, Vec<Tm>), DeclId)]) -> Tm {
            m.meter.probe();
            m.rewrite(t, &mut |m, t, _| {
                let (head, args) = spine(m.terms, t);
                let ((_, passed), g) = helpers.iter().find(|it| it.0.0 == head)?;
                let rest = args.get(passed.len()..)?.iter();
                let rest = Vec::from_iter(rest.map(|&a| named(m, a, helpers)));
                let name = a_name(m, 1, g.ix() as u32);
                Some(m.out().app(name, &rest))
            })
        }
        named(self.m, t, helpers)
    }

    /// All of a constructor's signature counts.
    pub fn is_in_a_type(&self, cx: Cx) -> bool {
        let kind = self.tree[self.ambient(cx).decl].kind;
        self.now.in_a_type || matches!(kind, DeclKind::Data { .. })
    }

    pub fn note_a_choice(&mut self, cx: Cx, e: TmId, goal: Val, chooses: bool) {
        let tree = self.tree;
        let form = |t| matches!(tree[t], Written::Sibling(_) | Written::Elim { .. });
        let in_a_body = !self.ambient(cx).declared_type || self.ambient(cx).in_where;
        let live = |&l: &u32| self.m.entry_at(cx.k, l) != Entry::Dead;
        let recurs = self.has_calls(cx) && self.recursion_around(cx).iter().all(live);
        let apart = self.ambient(cx).split || recurs;
        let held = |el: &mut Self| {
            chooses && apart && el.ends_in_data(cx, goal)
                || el.is_beside_a_form(cx)
                || in_a_body && el.group_holds(UNFOLD)
                || el.find_text(e, form).is_some()
                || !el.nothing_open() && el.sees_what_is_open(cx, goal)
        };
        if self.is_in_a_type(cx) && !self.in_an_entry(cx) && held(self) {
            self.matches.again.choose.insert(e);
        }
    }

    /// It ends in a universe or in plain data.
    fn ends_in_data(&mut self, cx: Cx, goal: Val) -> bool {
        let (mut k, mut goal) = (cx.k, self.m.former(goal));
        while goal.tag() == Tag::Pi {
            let (dom, x);
            dom = self.m.pi_dom(goal);
            (k, x) = self.m.assume(k, dom);
            goal = self.m.pi_cod(goal, x);
            goal = self.m.former(goal);
        }
        goal.as_universe().is_some() || crate::is_plainly_data(self.m, k, goal)
    }

    fn sees_what_is_open(&mut self, cx: Cx, goal: Val) -> bool {
        let entry = |l| [self.m.type_at(cx.k, l), self.m.value_at(cx.k, l)];
        let all = Vec::from_iter((0..cx.depth()).flat_map(entry).chain([goal]));
        all.into_iter().any(|v| self.m.open_in(v) != Open::Nothing)
    }

    /// `entries`: the terms of its lists that hold no call, each of which counts as a name.
    pub fn a_tactic_has_made(&mut self, cx: Cx, e: TmId, tm: Tm, entries: &[Tm], rests: Vec<TmId>) {
        let functions = Vec::from_iter(self.functions_around(cx).iter().map(|it| it.1));
        let mut plain = |t| {
            let t = self.m.zonk(cx.k, t);
            let t = self.one_side(t, cx.depth(), &functions, false);
            [t, self.bare_if_small(cx, t)]
        };
        let (entries, tm) = (
            Vec::from_iter(entries.iter().map(|&t| plain(t))),
            plain(tm)[0],
        );
        let tm = self.m.rewrite(tm, &mut |m, t, under| {
            let is = |it: &[Tm; 2]| it.iter().any(|&it| m.shift(it, under) == t);
            let k = entries.iter().position(is)?;
            Some(a_name(m, 2, k as u32))
        });
        let state = &mut self.matches.again;
        state.made_of.entry(e).or_default().push((cx, tm));
        state.rests.insert(e, rests);
        state.keeps(Kept::MadeOf(e));
    }

    pub fn note_the_lift(&mut self, cx: Cx, g: DeclId, it: [Tm; 2]) {
        let key = (self.ambient(cx).leaf, g);
        (self.matches.again.lifted.entry(key).or_default()).push((cx, it));
        self.matches.again.keeps(Kept::Lifted(key));
    }

    /// In a second reading: what the text became in the first, the last time it was read here.
    pub fn as_first_read(&mut self, cx: Cx, e: TmId) -> Res<Option<(Out, Val)>> {
        if !self.ambient(cx).second {
            return Ok(None);
        }
        let there = self.statement_around(cx);
        let all = self.matches.again.became.get(&(self.ambient(cx).leaf, e));
        let all = Vec::from_iter(all.into_iter().flatten().copied());
        match self
            .read_here(cx, all.iter().map(|it| it.0))
            .map(|k| all[k])
        {
            Some((was, tm, ty)) => match there {
                None => {
                    let ty = self.quote(was, ty);
                    Ok(Some((Out::term(tm), self.eval(cx, ty))))
                }
                Some((there, ..)) => {
                    let ty = self.quote(was, ty);
                    let [tm, ty] = [tm, ty].map(|t| self.carried_over(there, t, was));
                    let fault = |what| Finding::internal(self.tree.at(e), what);
                    let (tm, ty) = (tm.map_err(fault)?, ty.map_err(fault)?);
                    Ok(Some((Out::term(tm), self.eval(cx, ty))))
                }
