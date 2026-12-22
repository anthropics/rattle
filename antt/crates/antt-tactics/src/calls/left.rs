









                    todo.extend(self.m.terms.children(t));
                .iter()
                .map_or(Val::NONE, |it| self.as_known(it));
                .next()
                if all.insert(t) {
                Vec::from_iter(cases.into_iter().chain(self.m.body_text(holder, lv.held())));
                }
            // (a form of the cube may show one once it computes)
            _ => (self.m.parts(form).iter()).any(|it| self.holds_a_match(it, own)),
            _ => (self.m.parts(v).iter()).any(|it| self.captures(it, own)),
            _ => (self.m.parts(v).iter()).any(|it| self.has_an_eliminator(it)),
            _ if kind.is_closure() || form.tag() == Tag::Lam => self.captures(form, own),
            _ if matches!(self.m.view(form), View::Kan(_) | View::Cube(_)) => true,
            code = motive
            Kind::Call if self.made(self.def_called(v)) != Made::Text => self.holds_a_match(v, own),
            Kind::Cases | Kind::ElimPart if self.stems_from(v, own.1) => true,
            Kind::Elim | Kind::Cases | Kind::ElimPart => true,
            Kind::Var | Kind::Big | Kind::Str => false,
            Kind::Var | Kind::Blank | Kind::Big | Kind::Str => false,
            Kind::Var | Kind::Blank | Kind::Big | Kind::Str => false,
            let (holder, lv) = (self.holder(d).unwrap_or(d), Lenv::of(self.m.part(call, 0)));
            let cases = first.as_nat().map(|it| Tm(it as u32));
            let motive = self.m.parts(code).from(2 + self.m.params(code).len());
            let mut all = Set::default();
            let mut todo =
            Rc::new(all)
            return false;
            return false;
            return false;
            return known;
            return known;
            return known;
            return true;
            while let Some(t) = todo.pop() {
            }
        closure && own.contains(&self.m.text_in(code))
        if !self.has_an_eliminator(v) {
        if let Some(&known) = self.ways.left.holds.get(&(v, own.0, false)) {
        if let Some(&known) = self.ways.left.holds.get(&(v, own.0, true)) {
        if let Some(&known) = self.ways.left.values.get(&v) {
        if self.m.kind(code) == Kind::ElimPart {
        it
        it
        it
        let closure = self.m.kind_of(code).is_some_and(Kind::is_closure);
        let d = self.def_called(call);
        let form = self.as_written(v).v;
        let it = match kind {
        let it = match kind {
        let it = self.m.kind_of(form).is_some_and(|kind| match kind {
        let mut code = self.m.cases_as_written(cases);
        let own = self.ways.left.own.get(&d).cloned().unwrap_or_else(|| {
        let Some(first) = self.first_match(call) else {
        let Some(kind) = self.m.kind_of(v) else {
        let Some(kind) = self.m.kind_of(v) else {
        let v = self.as_known(v);
        self.holds.retain(|it, _| !it.0.meta());
        self.holds_a_match(end, (d, &own))
        self.m.deeper();
        self.m.deeper();
        self.m.holds_beside(size_of::<((Val, DefId, bool), bool)>());
        self.m.holds_beside(size_of::<((Val, DefId, bool), bool)>());
        self.m.holds_beside(size_of::<(Val, bool)>());
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.walk(1);
        self.spend(1);
        self.values.retain(|it, _| !it.meta());
        self.ways.left.holds.insert((v, own.0, false), it);
        self.ways.left.holds.insert((v, own.0, true), it);
        self.ways.left.own.insert(d, own.clone());
        self.ways.left.values.insert(v, it);
        }
        }
        }
        }
        }
        });
        });
        };
        };
        };
        };
        };
    /// `end`: the head form of the call with all frames over it. True also if the function recurses through a memo, or has no first match
    /// at variables.
    /// by function, all subterms of its body and of the cases of its first match
    /// by value and function, the answers of `holds_a_match` and, marked `true`, of `captures`
    /// Calls that an author wrote are not opened, and nothing under a binder is run.
    /// Drops what goes stale when a blank is solved.
    /// The same of a closure and what it holds, as far as that is computed already; only generated calls are opened.
    /// whether an eliminator stands in a value
    /// Whether the text of the cases is among `own`; for an eliminator that lacks arguments, the text of its motive.
    /// With nothing computed.
    fn captures(&mut self, v: Val, own: Own) -> bool {
    fn has_an_eliminator(&mut self, v: Val) -> bool {
    fn holds_a_match(&mut self, v: Val, own: Own) -> bool {
    fn stems_from(&mut self, cases: Val, own: &Set<Tm>) -> bool {
    holds: Map<(Val, DefId, bool), bool>,
    own: Map<DefId, Rc<Set<Tm>>>,
    pub fn forgets(&mut self) {
    pub(crate) fn keeps_a_match(&mut self, call: Val, end: Val) -> bool {
    values: Map<Val, bool>,
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Whether what a call computes to still holds a match of its function: only then is it worth reading the call by a clause.
/// A function, and its entry of `Left::own`.
impl Left {
impl Tc<'_, '_> {
pub(super) struct Left {
type Own<'x> = (DefId, &'x Set<Tm>);
use antt_values::{DefId, Kind, Lenv, Map, Set, Tag, Tm, Val, View};
use crate::Tc;
use std::rc::Rc;
use super::Made;
}
}
}
