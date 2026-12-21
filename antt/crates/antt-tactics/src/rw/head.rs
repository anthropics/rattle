// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The head of an entry's term, and which of its arguments the text writes.

use super::open::{as_a_blank, is_in_part};
use crate::Tc;
use crate::added::*;
use crate::list::Opened;
use antt_tree::rows::{Implicit, Kind};
use antt_tree::syntax::{self, ArgKind, BinderKind, DeclKind, TmId};
use antt_values::{Node, Set, Tm, View};

/// For each place of the head's telescope, the name of its binder if that is implicit; and how many places the text cannot write, since
/// blocks or clauses pass them. Only declared types have implicit binders: those of a definition, a `where` function and a field.
/// `written`: how many explicit arguments the text has, and how many arguments the term.
fn places(
    tc: &mut Tc,
    (text, head): (TmId, Tm),
    written: [usize; 2],
) -> Option<(Vec<Option<String>>, usize)> {
    let names = |all: &[Option<Implicit>]| {
        Vec::from_iter(all.iter().map(|it| Some(it.as_ref()?.name.clone())))
    };
    let tree = tc.tree;
    match (tree[text], tc.m.node(head)) {
        (syntax::Tm::Where(decl), _) => {
            let (DeclKind::Function { mut ty, .. }, mut own) = (tree[decl].kind, Vec::new()) else {
                return None;
            };
            while let syntax::Tm::Pi(binders, rest) = tree[ty] {
                for it in &tree[binders] {
                    let implicit = matches!(it.kind, BinderKind::Implicit | BinderKind::Instance);
                    let name =
                        |&x: &syntax::Var| implicit.then(|| tree.name(tree[x].name).to_string());
                    own.extend(tree[it.vars].iter().map(name));
                    own.extend(it.vars.is_empty().then_some(None));
                }
                ty = rest;
            }
            let mut explicit = (own.iter().enumerate()).filter(|it| it.1.is_none());
            let taken = explicit.nth(written[0]).map_or(own.len(), |it| it.0);
            let lifted = written[1].checked_sub(taken)?;
            Some(([vec![None; lifted], own].concat(), lifted))
        }
        (_, Node::Def(d, _)) => {
            let row = tc.row_of_def(d)?;
            let passed = row.shared_with(&tc.looks.around().blocks);
            let passed = passed.filter(|_| matches!(tree[text], syntax::Tm::Global(..)));
            Some((names(&row.telescope), passed.map_or(0, |it| it.1 as usize)))
        }
        (_, Node::Proj(of, label)) => {
            let ty = tc.type_of_lemma(tc.cx, of)?;
            let ty = tc.m.force(ty);
            let View::Record(r, _, params) = tc.m.view(ty) else {
                return None;
            };
            let labels = tc.m.labels(ty);
            let k = (tc.m.terms.labels(labels).iter()).position(|&it| it == label)?;
            let row = tc
                .looks
                .row(tc.looks.field(tc.m.outer_id(r.0).1, k as u32)?);
            matches!(row.kind, Kind::Field { .. }).then_some(())?;
            Some((names(row.telescope.get(params.len() + 1..)?), 0))
        }
        _ => None,
    }
}

/// The name of the implicit binder whose argument is number `j` of a definition's.
pub fn implicit_name<'a>(tc: &Tc<'a, '_>, head: Tm, j: usize) -> Option<&'a str> {
    let row = tc.row_of_def(tc.m.terms.def(head)?.0)?;
    Some(&row.telescope.get(j)?.as_ref()?.name)
}

/// Whether the side shows its blanks only in arguments of the head that the text leaves out or writes as `_`, and for which a comparison
/// has found a term, as in `sym (l _)`. `entry` is applied to `off` blanks that its text leaves off; `right`: the side is the right one.
pub fn shows_what_was_compared(tc: &mut Tc, entry: &Opened, off: usize, right: bool) -> bool {
    let tree = tc.tree;
    let syntax::Tm::App(text, written) = tree[entry.text] else {
        return false;
    };
