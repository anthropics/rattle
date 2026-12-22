















                        return false;
                        || self.made(d) == Made::Step && self.runs_on_a_memo(d);
                    body
                    body
                    bound.push(None);
                    bound.push(Some(value));
                    bound.truncate(bound.len().saturating_sub(x as usize));
                    let Some(Some(value)) = bound.pop() else {
                    return self.is_derived(d, |it| it.rec)
                    return true;
                    value
                    };
                .is_some_and(below)
                .next_back()
                // (functions that are declared together reach their memo through a shared part)
                if derived.and_then(which) == Some(own) {
                let data = self.m.outer_id(data.0).1;
                let derived = self.looks.derived(Sort { data, sort });
                node => return matches!(node, Node::OutS(_) | Node::Coe(_)),
                Node::Def(d, _) => {
                Node::Elim(..) | Node::Proj(..) | Node::ExtApp(..) => return true,
                Node::Lam(_, body) | Node::ExtLam(body) => {
                Node::Let(_, value, body) => {
                Node::The(_, it) | Node::App(it, _) => it,
                Node::Var(x) => {
                return true;
                }
                }
                }
                }
                }
            && self.m.terms.var(it) == Some(0)
            (None, true) => Made::Shared,
            (Some(row), _) if row.body.is_some() => Made::Case,
            .extend(all.into_iter().filter(|it| seen.insert(it.0)));
            _ => return Made::Text,
            _ if self.is_derived(d, |it| it.rec) => return Made::Step,
            false => part,
            if let Node::Data(data, sort, _) = self.m.node(t) {
            if self.is_headed_by(dom, |it| it.below_ty) {
            inner = cases;
            let cases = self.m.force(name);
            let kids = self.m.terms.children(t).iter();
            let name = (self.m).call_value(d, lv, &parts.from(1).to(params as usize).to_vec());
            return false;
            return known;
            return known;
            return Made::Step;
            return Made::Where;
            return;
            return;
            return;
            self.known.insert(cases, name);
            self.met.push((cases, name));
            self.ways.names.learns(&[(cases, name)]);
            t = match self.m.node(t) {
            todo.extend(kids.filter(|&&it| seen.insert(it)));
            true => Made::Step,
            ty = cod;
            || !names::segments(self.name_of(d.0))
            }
            }
            };
        (sort == self.m.aux(frame)).then_some(name)
        body.is_some_and(|t| self.is_headed_by(self.m.terms.lams(t).1, |it| it.rec))
        false
        false
        for &(cases, name) in all {
        head.is_some_and(|it| self.is_derived(it.0, which))
        if let Node::Let(_, cases, it) = self.m.node(inner)
        if let Some(&known) = self.made.get(&d) {
        if let Some(&known) = self.ways.by_cases.get(&(d, held)) {
        if names::names_a_calls_term(name) || coerces && row.is_none() {
        if row.is_some_and(|it| it.of.is_some() && it.body.is_some()) {
        if self.locals.contains(&d)
        if self.m.force(on).stuck() {
        it
        it
        let (d, held) = (self.def_called(call), Lenv::of(self.m.part(call, 0)).held());
        let (d, parts) = (self.def_called(call), self.m.parts(call));
        let (holder, unfolds) = (self.holder(d).unwrap_or(d), self.m.unfolds(d, held));
        let (mut seen, all) = (Set::default(), self.met.split_off(from));
        let (mut todo, mut seen) = (vec![self.m.type_text(d)], Set::default());
        let (params, mut inner) = self.m.terms.lams(body);
        let below = |it| matches!(it, Segment::User(it) if it.to_lowercase().contains("below"));
        let body = (unfolds && self.made(d) != Made::Case).then(|| self.m.body_text(holder, held));
        let body = self.m.body_text(d, self.cx.held());
        let cases = self.m.cases_as_written(cases);
        let cases = self.m.open(self.m.part(frame, 1));
        let coerces = (self.looks.prim()).is_some_and(|it| it.coerced == self.m.outer_id(d.0).1);
        let head = self.m.terms.def(self.m.terms.head_of(t));
        let it = body.flatten().is_some_and(|t| self.begins_by_cases(t));
        let it = self.made_anew(d);
        let local = self.locals.iter().position(|&it| it == d);
        let lv = Lenv::of(parts.get(0));
        let mut bound = Vec::new();
        let mut ty = self.m.type_text(d);
        let name = *self.ways.names.known.get(&cases)?;
        let name = self.local_name(d).unwrap_or_else(|| self.name_of(d.0));
        let own = self.m.outer_id(d.0).1;
        let part = match (row, names::numbered_by_antt(name)) {
        let row = local.map(|k| &self.local_rows[k]);
        let Some((_, indices, _)) = self.m.terms.cases(inner) else {
        let Some(body) = self.m.body_text(d, lv.held()) else {
        let Some(on) = parts.iter().nth(1 + params as usize + indices) else {
        let sort = self.m.terms.cases(self.m.text_in(cases))?.0;
        loop {
        match self.takes_a_memo(d) || part == Made::Shared && self.runs_on_a_memo(d) {
        self.made.insert(d, it);
        self.met
        self.met[from..].into()
        self.ways.by_cases.insert((d, held), it);
        while let Node::Pi(dom, cod) = self.m.node(ty) {
        while let Some(t) = todo.pop() {
        {
        {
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
    /// a generated and numbered part of an earlier declaration, such as shared cases
    /// all that this walk has met
    /// another part with a body that was made for the declaration being checked, such as a compiled case
    /// bound by `where` in the declaration that is being checked
    /// generated code that stands for no call: a tactic's term, the coercion of `rw`, the parts of a recursion through a memo
    /// If the call has chosen no case and its function is just an eliminator's cases under parameters, the function at these parameters becomes their name.
    /// saves the search: those asked for all have `below` in theirs.
    /// The entries of `met` from position `from` on, each once.
    /// The kind of `d`.
    /// The name of the cases in an eliminator's frame, if they have one: a function of the frame's indices and of what it takes apart.
    /// the same in the order met, so that a reading can tell which it has met
    /// Whether `d` is what `which` picks among the definitions derived for a data type that the type of `d` names. The test of the name only
    /// Whether an argument's type is a derived `Below`, the results of a recursion so far.
    /// Whether the body of the call's function begins with an elimination, under binders, `let`s, annotations and applications.
    /// Whether the body, under its λs, is a call of a derived `rec_below`.
    /// written by an author, or as good as written
    Case,
    fn begins_by_cases(&mut self, mut t: Tm) -> bool {
    fn is_headed_by(&mut self, t: Tm, which: fn(&Derived) -> Option<u32>) -> bool {
    fn made_anew(&mut self, d: DefId) -> Made {
    fn runs_on_a_memo(&mut self, d: DefId) -> bool {
    fn takes_a_memo(&mut self, d: DefId) -> bool {
    pub fn learns(&mut self, all: &[(Val, Val)]) {
    pub fn made(&mut self, d: DefId) -> Made {
    pub fn since(&mut self, from: usize) -> Rc<[(Val, Val)]> {
    pub known: Map<Val, Val>,
    pub met: Vec<(Val, Val)>,
    pub(crate) fn cases_by_name(&mut self, frame: Val) -> Option<Val> {
    pub(super) fn is_by_cases(&mut self, call: Val) -> bool {
    pub(super) fn is_derived(&mut self, d: DefId, which: fn(&Derived) -> Option<u32>) -> bool {
    pub(super) fn may_name_cases(&mut self, call: Val) {
    Shared,
    Step,
    Text,
    Where,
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
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Where a definition comes from, which decides whether its calls are shown; and generated definitions as names for an eliminator's cases.
/// The cases of eliminators, each with a call of the generated definition that is just these cases.
/// The kinds of definition that a reading tells apart (s4, appendix B, lists the generated ones).
impl Names {
impl Tc<'_, '_> {
pub enum Made {
pub(crate) struct Names {
use antt_tree::ids::Sort;
use antt_tree::names::{self, Segment};
use antt_tree::rows::Derived;
use antt_values::{DefId, Lenv, Map, Node, Set, Tm, Val};
use crate::Tc;
use std::rc::Rc;
}
}
}
}
