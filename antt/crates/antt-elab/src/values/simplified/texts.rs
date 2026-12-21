// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the text of a definition shows, with nothing computed.

use super::super::read::Reader;
use antt_terms::globals::DefBody;
use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
use antt_values::{Binder, Node, Val, View};

/// Through how many definitions the body of a λ may come to a type former, to count as a statement.
const DEFINITIONS_DEEP: usize = 4;
/// How many nodes of a body [`projected_parameters`] goes over.
pub(super) const NODES_LOOKED_AT: usize = 256;

/// With what a definition's body takes something apart at its head.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum Heads {
    /// a match on a data type
    AnEliminator,
    /// a field, a path at dimensions, `out_s` or a coercion: none chooses a clause
    Another,
}

/// The node at the head of `t`, once λs, ascriptions, `let`s and arguments are stripped off. A variable that one of those `let`s binds is followed to its value.
pub(super) fn head(ts: &Terms, mut t: TmId) -> Tm {
    let mut binders: Vec<Option<TmId>> = Vec::new();
    loop {
        t = match ts.get(t) {
            Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) | Tm::ExtLam(_, b) => {
                binders.push(None);
                b
            }
            Tm::Let(_, _, v, b) => {
                binders.push(Some(v));
                b
            }
            Tm::The(_, it) | Tm::App(it, _) => it,
            variable @ Tm::Var(Ix(i)) => {
                let at = binders.len().checked_sub(1 + i as usize);
                let Some((at, value)) = at.and_then(|at| Some((at, binders[at]?))) else {
                    return variable;
                };
                binders.truncate(at);
                value
            }
            it => return it,
        }
    }
}

/// `None` if the [`head`] of the body `t` takes nothing apart.
pub(in super::super) fn headed_by_an_elimination(ts: &Terms, t: TmId) -> Option<Heads> {
    match head(ts, t) {
        Tm::Elim(..) => Some(Heads::AnEliminator),
        Tm::Proj(..) | Tm::ExtApp(_) | Tm::OutS(_) | Tm::Coe(..) => Some(Heads::Another),
        _ => None,
    }
}

/// The body under its leading λs, and how many those are. A λ over a proof is not counted: the definition that holds a sealed body may begin with one.
fn under_its_binders(ts: &Terms, mut t: TmId) -> (TmId, usize) {
    let mut binders = 0;
    loop {
        t = match ts.get(t) {
            Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) => {
                binders += 1;
                b
            }
            Tm::LamP(_, b) | Tm::The(_, b) => b,
            _ => return (t, binders),
        }
    }
}

/// Whether the body does nothing at its head but project and call: it ends in a definition, or in a variable that is not applied. In a record literal the look goes on
/// in `field`, which is taken of the body next. `builds`: such a literal has to come first.
pub(super) fn calls_and_projects(
    ts: &Terms,
    mut t: TmId,
    mut field: Option<Name>,
    mut builds: bool,
) -> bool {
    let mut applied = false;
    loop {
        t = match ts.get(t) {
            Tm::Lam(_, it) | Tm::LamP(_, it) | Tm::The(_, it) | Tm::Let(.., it) => it,
            Tm::Rec(all) => {
                let mut all = (0..all.len()).map(|k| ts.field(all, k));
                let wanted = field.take();
                let Some((_, it)) = all.find(|it| Some(it.0) == wanted) else {
                    return true;
                };
                builds = false;
                it
            }
            _ if builds => return false,
            Tm::Proj(it, _) => it,
            Tm::App(it, _) => {
                applied = true;
                it
            }
            head => return matches!(head, Tm::Def(..)) || !applied && matches!(head, Tm::Var(_)),
        }
    }
}

/// Whether a record literal stands under the body's λs, ascriptions and `let`s.
pub(super) fn is_written_as_a_record(ts: &Terms, mut body: TmId) -> bool {
    while let Tm::Lam(_, it) | Tm::LamP(_, it) | Tm::The(_, it) | Tm::Let(.., it) = ts.get(body) {
