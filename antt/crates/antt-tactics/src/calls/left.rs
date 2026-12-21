// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether what a call computes to still holds a match of its function: only then is it worth reading the call by a clause.

use super::Made;
use crate::Tc;
use antt_values::{DefId, Kind, Lenv, Map, Set, Tag, Tm, Val, View};
use std::rc::Rc;

#[derive(Default)]
pub(super) struct Left {
    /// by function, all subterms of its body and of the cases of its first match
    own: Map<DefId, Rc<Set<Tm>>>,
    /// by value and function, the answers of `holds_a_match` and, marked `true`, of `captures`
    holds: Map<(Val, DefId, bool), bool>,
    /// whether an eliminator stands in a value
    values: Map<Val, bool>,
}

impl Left {
    /// Drops what goes stale when a blank is solved.
    pub fn forgets(&mut self) {
        self.holds.retain(|it, _| !it.0.meta());
        self.values.retain(|it, _| !it.meta());
    }
}

/// A function, and its entry of `Left::own`.
type Own<'x> = (DefId, &'x Set<Tm>);

impl Tc<'_, '_> {
    /// `end`: the head form of the call with all frames over it. True also if the function recurses through a memo, or has no first match
    /// at variables.
    pub(crate) fn keeps_a_match(&mut self, call: Val, end: Val) -> bool {
        let Some(first) = self.first_match(call) else {
            return true;
        };
        let d = self.def_called(call);
        let own = self.ways.left.own.get(&d).cloned().unwrap_or_else(|| {
            let (holder, lv) = (self.holder(d).unwrap_or(d), Lenv::of(self.m.part(call, 0)));
            let cases = first.as_nat().map(|it| Tm(it as u32));
            let mut todo =
                Vec::from_iter(cases.into_iter().chain(self.m.body_text(holder, lv.held())));
            let mut all = Set::default();
            while let Some(t) = todo.pop() {
                if all.insert(t) {
                    todo.extend(self.m.terms.children(t));
                }
            }
            Rc::new(all)
        });
        self.ways.left.own.insert(d, own.clone());
        self.holds_a_match(end, (d, &own))
    }

    /// Calls that an author wrote are not opened, and nothing under a binder is run.
    fn holds_a_match(&mut self, v: Val, own: Own) -> bool {
        self.m.meter.probe();
        if let Some(&known) = self.ways.left.holds.get(&(v, own.0, false)) {
            return known;
        }
        if !self.has_an_eliminator(v) {
            return false;
        }
        self.m.deeper();
        self.spend(1);
        let form = self.as_written(v).v;
