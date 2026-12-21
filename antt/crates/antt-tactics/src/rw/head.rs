





                        |&x: &syntax::Var| implicit.then(|| tree.name(tree[x].name).to_string());
                    let implicit = matches!(it.kind, BinderKind::Implicit | BinderKind::Instance);
                    let name =
                    own.extend(it.vars.is_empty().then_some(None));
                    own.extend(tree[it.vars].iter().map(name));
                ((from..own).find(so), t)
                .looks
                .row(tc.looks.field(tc.m.outer_id(r.0).1, k as u32)?);
                for it in &tree[binders] {
                let so = |&j: &usize| name(j) == Some(tree.name(label.label.name));
                return None;
                return None;
                ty = rest;
                }
            .filter(|it| it.1 == 0 && written.contains(&it.0))
            .map(|it| it.0),
            ArgKind::Explicit(t) => (paired.next().inspect(|&&j| from = j + 1).copied(), t),
            ArgKind::Levels(_) => continue,
            ArgKind::Named(label, t) => {
            continue;
            let (DeclKind::Function { mut ty, .. }, mut own) = (tree[decl].kind, Vec::new()) else {
            let found = |j, x| implicit_name(tc, f, j).is_some() && as_a_blank(tc, x).is_none();
            let k = (tc.m.terms.labels(labels).iter()).position(|&it| it == label)?;
            let kept = args.iter().enumerate().filter(|&(j, &x)| !found(j, x));
            let labels = tc.m.labels(ty);
            let lifted = written[1].checked_sub(taken)?;
            let mut explicit = (own.iter().enumerate()).filter(|it| it.1.is_none());
            let passed = passed.filter(|_| matches!(tree[text], syntax::Tm::Global(..)));
            let passed = row.shared_with(&tc.looks.around().blocks);
            let row = tc
            let row = tc.row_of_def(d)?;
            let taken = explicit.nth(written[0]).map_or(own.len(), |it| it.0);
            let ty = tc.m.force(ty);
            let ty = tc.type_of_lemma(tc.cx, of)?;
            let View::Record(r, _, params) = tc.m.view(ty) else {
            matches!(row.kind, Kind::Field { .. }).then_some(())?;
            Some(([vec![None; lifted], own].concat(), lifted))
            Some((names(&row.telescope), passed.map_or(0, |it| it.1 as usize)))
            Some((names(row.telescope.get(params.len() + 1..)?), 0))
            Some(Ok(_))
            tc.m.first_open(if right { it.1 } else { it.0 }),
            todo.extend(kept.map(|it| *it.1).chain([f]));
            todo.extend(terms.children(t));
            while let syntax::Tm::Pi(binders, rest) = tree[ty] {
            written.extend(tc.pattern_of(&[], t).levels);
            }
            }
            };
            };
        !matches!(
        (!(j < own && omitted[j] && in_part[j])).then(|| tc.m.later_in(tc.cx.env, t))
        (_, Node::Def(d, _)) => {
        (_, Node::Proj(of, label)) => {
        (syntax::Tm::Where(decl), _) => {
        )
        .filter(|_| settled.contains(&None));
        .filter_map(|l| terms.atom(l));
        .into_iter()
        .type_of_lemma(tc.cx, head)
        _ => None,
        alone
        if !(terms.hole(t) && seen.insert(t)) {
        if args.is_empty() && terms.children(t).is_empty() || as_a_blank(tc, f).is_some() {
        let (f, args) = terms.applied(t);
        let (place, t) = match it.kind {
        let ty = tc.open_some(ty, &settled, args.len()).1;
        place.inspect(|&j| omitted[j] = matches!(tree[t], syntax::Tm::Blank));
        return false;
        return false;
        return Vec::new();
        tc.ends(ty)
        term = body;
        Vec::from_iter(all.iter().map(|it| Some(it.as_ref()?.name.clone())))
        }
        }
        }
        }
        }
        } else if args.is_empty() {
        } else {
        };
    (text, head): (TmId, Tm),
    )
    ends.is_some_and(|it| {
    for it in &tree[written] {
    if !in_part[..own].contains(&true) {
    let (head, args) = tc.m.terms.applied(entry.term);
    let (mut omitted, mut from) = (Vec::from_iter((0..own).map(|j| name(j).is_some())), passed);
    let (mut seen, mut written) = (Set::default(), Vec::new());
    let (places, passed) = places(tc, (text, head), [explicit, own]).unwrap_or_default();
    let (terms, (head, args)) = (tc.m.terms, tc.m.terms.applied(term));
    let alone = Vec::from_iter(own)
    let ends = ty.and_then(|ty| {
    let explicit = tree[written].iter().filter(is_explicit).count();
    let explicit = |&(j, _): &(usize, &Tm)| implicit_name(tc, head, j).is_none();
    let in_part = Vec::from_iter(args.iter().map(|&t| is_in_part(tc, t)));
    let is_explicit = |it: &&syntax::Arg| matches!(it.kind, ArgKind::Explicit(_));
    let mut paired = open_places[open_places.len().saturating_sub(explicit)..].iter();
    let mut todo = Vec::from_iter(args.iter().enumerate().filter(explicit).map(|it| *it.1));
    let name = |j: usize| places.get(j).and_then(Option::as_deref);
    let names = |all: &[Option<Implicit>]| {
    let open_places = Vec::from_iter((0..own).filter(|&j| name(j).is_none()));
    let own = args.len() - off;
    let own = terms.levels(own).iter().map(|&l| tc.m.solved_level(l));
    let row = tc.row_of_def(tc.m.terms.def(head)?.0)?;
    let settled = Vec::from_iter(args.iter().enumerate().map(stays));
    let Some((_, own)) = terms.def(head) else {
    let stays = |(j, &t): (usize, &Tm)| {
    let syntax::Tm::App(text, written) = tree[entry.text] else {
    let tree = tc.tree;
    let tree = tc.tree;
    let ty = tc
    match (tree[text], tc.m.node(head)) {
    Some(&row.telescope.get(j)?.as_ref()?.name)
    tc: &mut Tc,
    Vec::from_iter(
    while let Node::Let(.., body) = tc.m.node(term) {
    while let Some(t) = todo.pop() {
    written: [usize; 2],
    }
    }
    }
    }
    }
    })
    });
    };
    };
    };
    };
) -> Option<(Vec<Option<String>>, usize)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The head of an entry's term, and which of its arguments the text writes.
/// `written`: how many explicit arguments the text has, and how many arguments the term.
/// blocks or clauses pass them. Only declared types have implicit binders: those of a definition, a `where` function and a field.
/// For each place of the head's telescope, the name of its binder if that is implicit; and how many places the text cannot write, since
/// has found a term, as in `sym (l _)`. `entry` is applied to `off` blanks that its text leaves off; `right`: the side is the right one.
/// of that argument's type waits, it settles them, so the place must not. What a comparison has found for an implicit argument does not count as written.
/// The name of the implicit binder whose argument is number `j` of a definition's.
/// The open levels at which the definition at the head of the term stands and which an explicit argument writes again. Where a comparison
/// Whether the side shows its blanks only in arguments of the head that the text leaves out or writes as `_`, and for which a comparison
fn places(
pub fn implicit_name<'a>(tc: &Tc<'a, '_>, head: Tm, j: usize) -> Option<&'a str> {
pub fn levels_written_again(tc: &mut Tc, mut term: Tm) -> Vec<u32> {
pub fn shows_what_was_compared(tc: &mut Tc, entry: &Opened, off: usize, right: bool) -> bool {
use antt_tree::rows::{Implicit, Kind};
use antt_tree::syntax::{self, ArgKind, BinderKind, DeclKind, TmId};
use antt_values::{Node, Set, Tm, View};
use crate::added::*;
use crate::list::Opened;
use crate::Tc;
use super::open::{as_a_blank, is_in_part};
}
}
}
}
