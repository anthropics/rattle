
















                        None => return false,
                        Some(body) => body,
                    binders += 1;
                    it
                    match self.m.body_text(d, held) {
                    return true;
                    return variable;
                    through += 1;
                    }
                applied = true;
                b
                b
                b
                binders += 1;
                binders.push(None);
                binders.push(Some(v));
                binders.truncate(at);
                builds = false;
                it
                it
                it => return matches!(it, Node::Data(..) | Node::Record(..)),
                it => return Some(binders <= given && matches!(it, Tm::Var(_))),
                let at = binders.len().checked_sub(1 + i as usize);
                let mut all = (0..all.len()).map(|k| ts.field(all, k));
                let Some((_, it)) = all.find(|it| Some(it.0) == wanted) else {
                let Some((at, value)) = at.and_then(|at| Some((at, binders[at]?))) else {
                let wanted = field.take();
                Node::Def(d, _) if through < DEFINITIONS_DEEP && !self.m.is_sealed(d) => {
                Node::Lam(Binder::Term, it) | Node::The(_, it) | Node::App(it, _) => it,
                Node::Pi(..) | Node::RecTy(..) | Node::Ext(..) => return true,
                Tm::Lam(_, it) => {
                Tm::LamP(_, it) if sealed && binders == 0 => it,
                Tm::The(_, it) => it,
                value
                }
                }
                };
                };
            && let Tm::Var(Ix(i)) = ts.get(of)
            _ => None,
            _ => return (t, binders),
            _ if builds => return false,
            found.extend(i.checked_sub(over).and_then(place));
            head => return matches!(head, Tm::Def(..)) || !applied && matches!(head, Tm::Var(_)),
            it => return it,
            let place = |i: u32| binders.checked_sub(1 + i as usize);
            return false;
            return it.body.term();
            return None;
            t = match self.m.node(t) {
            t = match self.ts.get(t) {
            Tm::App(it, _) => {
            Tm::Def(holder, _) => self.g.def(holder)?.body.term(),
            Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) => {
            Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) | Tm::ExtLam(_, b) => {
            Tm::Lam(_, it) | Tm::LamP(_, it) | Tm::The(_, it) | Tm::Let(.., it) => it,
            Tm::LamP(_, b) | Tm::The(_, b) => b,
            Tm::Let(_, _, v, b) => {
            Tm::Proj(it, _) => it,
            Tm::Rec(all) => {
            Tm::The(_, it) | Tm::App(it, _) => it,
            todo.extend(ts.children_under(t).iter().map(|it| (it.0, over + it.1)));
            ty = Some(self.ts.get(then));
            variable @ Tm::Var(Ix(i)) => {
            }
            }
            }
            }
            }
            }
            }
            }
        _ => None,
        body = it;
        if it.body != DefBody::Sealed {
        if let Tm::Proj(of, _) = ts.get(t)
        let (held, mut through) = (self.m.scope_of(f).lv.held(), 0);
        let (mut t, mut binders) = (self.body_through_a_seal(d)?, 0);
        let it = self.g.def(d)?;
        let mut ty = self.g.def(d).map(|it| self.ts.get(it.ty));
        let sealed = self.g.def(d)?.body == DefBody::Sealed;
        let Some((t, over)) = todo.pop() else { break };
        let Tm::SubTy(_, _, value) = self.ts.get(it.ty) else {
        let View::Lam(_, mut t) = self.m.view(f) else {
        loop {
        loop {
        match head(self.ts, value) {
        matches!(ty, Some(Tm::Type(_)))
        return false;
        self.g.def(d).is_some_and(|it| so(&it.name))
        self.g.def(d)?.body.term()
        t = match ts.get(t) {
        t = match ts.get(t) {
        t = match ts.get(t) {
        Tm::Elim(..) => Some(Heads::AnEliminator),
        Tm::Proj(..) | Tm::ExtApp(_) | Tm::OutS(_) | Tm::Coe(..) => Some(Heads::Another),
        while let Some(Tm::Pi(_, _, then) | Tm::SubTy(then, ..)) = ty {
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
        } else {
        };
        };
    /// a field, a path at dimensions, `out_s` or a coercion: none chooses a clause
    /// a match on a data type
    /// The body of a definition that is not sealed.
    /// The text that `d` is defined by. A sealed constant has none of its own: its type, a subtype, names the definition that holds the body, and that one's is given.
    /// Whether the body is one of its parameters, all of them terms and given.
    /// Whether the body of the λ `f` is written as a type former, or as a call whose text leads to one within [`DEFINITIONS_DEEP`] definitions that are not sealed.
    /// Whether the type of `d`, as it is written, ends in a universe.
    all.any(|it| it.0 == label && matches!(head(ts, it.1), Tm::Def(..)))
    AnEliminator,
    Another,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    for _ in 0..NODES_LOOKED_AT {
    found
    let (mut todo, mut found) = (vec![(under, 0)], Vec::new());
    let (under, binders) = under_its_binders(ts, body);
    let mut all = (0..all.len()).map(|k| ts.field(all, k));
    let mut applied = false;
    let mut binders = 0;
    let mut binders: Vec<Option<TmId>> = Vec::new();
    let Tm::Rec(all) = head(ts, body) else {
    loop {
    loop {
    loop {
    match head(ts, t) {
    matches!(ts.get(body), Tm::Rec(_))
    mut builds: bool,
    mut field: Option<Name>,
    mut t: TmId,
    pub(in super::super) fn body_through_a_seal(&self, d: DefId) -> Option<TmId> {
    pub(in super::super) fn is_written_as_a_statement(&mut self, f: Val) -> bool {
    pub(super) fn body_in_the_open(&self, d: DefId) -> Option<TmId> {
    pub(super) fn is_a_parameter(&self, d: DefId, given: usize) -> Option<bool> {
    pub(super) fn is_named(&self, d: DefId, so: impl Fn(&str) -> bool) -> bool {
    pub(super) fn states_a_type(&self, d: DefId) -> bool {
    reason = "of a definition that heads a value in hand, or that such a definition's text names; the machine notes what it opens"
    ts: &Terms,
    while let Tm::Lam(_, it) | Tm::LamP(_, it) | Tm::The(_, it) | Tm::Let(.., it) = ts.get(body) {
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
#[derive(Clone, Copy, PartialEq, Eq)]
#[expect(
) -> bool {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the text of a definition shows, with nothing computed.
/// `None` if the [`head`] of the body `t` takes nothing apart.
/// How many nodes of a body [`projected_parameters`] goes over.
/// in `field`, which is taken of the body next. `builds`: such a literal has to come first.
/// The body under its leading λs, and how many those are. A λ over a proof is not counted: the definition that holds a sealed body may begin with one.
/// The node at the head of `t`, once λs, ascriptions, `let`s and arguments are stripped off. A variable that one of those `let`s binds is followed to its value.
/// The positions of the parameters of which the body takes a field, as far as its first [`NODES_LOOKED_AT`] nodes show.
/// Through how many definitions the body of a λ may come to a type former, to count as a statement.
/// Whether a record literal heads the body, and a definition heads its field `label`.
/// Whether a record literal stands under the body's λs, ascriptions and `let`s.
/// Whether the body does nothing at its head but project and call: it ends in a definition, or in a variable that is not applied. In a record literal the look goes on
/// With what a definition's body takes something apart at its head.
const DEFINITIONS_DEEP: usize = 4;
fn under_its_binders(ts: &Terms, mut t: TmId) -> (TmId, usize) {
impl Reader<'_, '_> {
pub(in super::super) enum Heads {
pub(in super::super) fn headed_by_an_elimination(ts: &Terms, t: TmId) -> Option<Heads> {
pub(super) const NODES_LOOKED_AT: usize = 256;
pub(super) fn calls_and_projects(
pub(super) fn field_calls_a_definition(ts: &Terms, body: TmId, label: Name) -> bool {
pub(super) fn head(ts: &Terms, mut t: TmId) -> Tm {
pub(super) fn is_written_as_a_record(ts: &Terms, mut body: TmId) -> bool {
pub(super) fn projected_parameters(ts: &Terms, body: TmId) -> Vec<usize> {
use antt_terms::globals::DefBody;
use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
use antt_values::{Binder, Node, Val, View};
use super::super::read::Reader;
}
}
}
}
}
}
}
}
}
