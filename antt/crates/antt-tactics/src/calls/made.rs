// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a definition comes from, which decides whether its calls are shown; and generated definitions as names for an eliminator's cases.

use crate::Tc;
use antt_tree::ids::Sort;
use antt_tree::names::{self, Segment};
use antt_tree::rows::Derived;
use antt_values::{DefId, Lenv, Map, Node, Set, Tm, Val};
use std::rc::Rc;

/// The kinds of definition that a reading tells apart (s4, appendix B, lists the generated ones).
#[derive(Clone, Copy, PartialEq)]
pub enum Made {
    /// bound by `where` in the declaration that is being checked
    Where,
    /// written by an author, or as good as written
    Text,
    /// a generated and numbered part of an earlier declaration, such as shared cases
    Shared,
    /// another part with a body that was made for the declaration being checked, such as a compiled case
    Case,
    /// generated code that stands for no call: a tactic's term, the coercion of `rw`, the parts of a recursion through a memo
    Step,
}

/// The cases of eliminators, each with a call of the generated definition that is just these cases.
#[derive(Default)]
pub(crate) struct Names {
    /// all that this walk has met
    pub known: Map<Val, Val>,
    /// the same in the order met, so that a reading can tell which it has met
    pub met: Vec<(Val, Val)>,
}

impl Names {
    pub fn learns(&mut self, all: &[(Val, Val)]) {
        for &(cases, name) in all {
            self.known.insert(cases, name);
            self.met.push((cases, name));
        }
    }

    /// The entries of `met` from position `from` on, each once.
    pub fn since(&mut self, from: usize) -> Rc<[(Val, Val)]> {
        let (mut seen, all) = (Set::default(), self.met.split_off(from));
        self.met
            .extend(all.into_iter().filter(|it| seen.insert(it.0)));
        self.met[from..].into()
    }
}

impl Tc<'_, '_> {
    /// The kind of `d`.
    pub fn made(&mut self, d: DefId) -> Made {
        if let Some(&known) = self.made.get(&d) {
            return known;
        }
        let it = self.made_anew(d);
        self.made.insert(d, it);
        it
    }

    fn made_anew(&mut self, d: DefId) -> Made {
        let local = self.locals.iter().position(|&it| it == d);
        let row = local.map(|k| &self.local_rows[k]);
        if row.is_some_and(|it| it.of.is_some() && it.body.is_some()) {
            return Made::Where;
        }
        let name = self.local_name(d).unwrap_or_else(|| self.name_of(d.0));
        let coerces = (self.looks.prim()).is_some_and(|it| it.coerced == self.m.outer_id(d.0).1);
        if names::names_a_calls_term(name) || coerces && row.is_none() {
            return Made::Step;
        }
        let part = match (row, names::numbered_by_antt(name)) {
            (Some(row), _) if row.body.is_some() => Made::Case,
            (None, true) => Made::Shared,
            _ if self.is_derived(d, |it| it.rec) => return Made::Step,
            _ => return Made::Text,
        };
        match self.takes_a_memo(d) || part == Made::Shared && self.runs_on_a_memo(d) {
            true => Made::Step,
            false => part,
        }
    }

    /// Whether `d` is what `which` picks among the definitions derived for a data type that the type of `d` names. The test of the name only
    /// saves the search: those asked for all have `below` in theirs.
    pub(super) fn is_derived(&mut self, d: DefId, which: fn(&Derived) -> Option<u32>) -> bool {
        let below = |it| matches!(it, Segment::User(it) if it.to_lowercase().contains("below"));
        if self.locals.contains(&d)
            || !names::segments(self.name_of(d.0))
                .next_back()
                .is_some_and(below)
        {
            return false;
        }
        let (mut todo, mut seen) = (vec![self.m.type_text(d)], Set::default());
        let own = self.m.outer_id(d.0).1;
        while let Some(t) = todo.pop() {
            if let Node::Data(data, sort, _) = self.m.node(t) {
                let data = self.m.outer_id(data.0).1;
                let derived = self.looks.derived(Sort { data, sort });
                if derived.and_then(which) == Some(own) {
                    return true;
                }
            }
