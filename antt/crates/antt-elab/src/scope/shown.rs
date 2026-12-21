// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a definition shows to other modules, and what it may not show them.
//!
//! The rule: a private definition cannot show up in a public unfoldable definition (or abbrev) unless it is unfolded there (or is
//! an abbrev), in which case it will be unfolded by the printer in any context where it is not visible. Its goal is that whatever antt prints in a
//! module can be written there: a body that other modules can come to see names nothing that they cannot name, unless a print can unfold it for them.
//!
//! This file holds the refusal. A definition is SHOWN if it is `pub` and other modules can unfold it: it is an `abbrev`, or it is marked
//! `unfoldable`. In the body of a shown definition, its `where` blocks included, a private definition, of the file or of a module above it, is allowed only if it
//! unfolds there: it is an `abbrev`; or it is named on the shown definition's `unfolding` line, on the line of a definition that is named there, and so on. To
//! name one function of a `mutual` block is to name them all. (To name a private function of the shown definition's own block is allowed: the block unfolds
//! as a whole. Its body is held to the rule.) Of a definition of another file only its own name counts: what its line or its block unfolds with it is not known here.
//!
//! Four rules widen it:
//! - what unfolds in a shown body is shown with it, so its own body is held to the rule too ([`Scoper::goes_through`]). So is a `pub` definition that the line of an
//!   `unfoldable pub` one opens for other modules.
//! - the signature of every `pub` declaration is held to it, with nothing unfolded ([`Scoper::signature_shows_nothing_private`]).
//! - a private data type, record, constructor or axiom of the file has no body, so it is never allowed.
//! - an `abbrev` with an `unfolding` line of its own unfolds only where what that line names does, and an `unfold g in e` needs `g` on the line, unless it is a field whose type has one element at most.

use super::*;
use crate::hash::Map;
use crate::matter::scope::{Finding, MOST_FURTHER, MarksThatShow, ShownDefinition, ShownItem};

/// What the rule needs to know of a definition that the file has declared ([`Scoper::definitions`]).
#[derive(Clone, Debug)]
pub(super) struct Declared {
    /// it is an `abbrev`
    abbreviation: bool,
    /// it is an `axiom`: it has no body, so nothing unfolds it, whatever line names it, and it takes no `abbrev`
    axiom: bool,
    /// what unfolds wherever it does: the definitions on its `unfolding` line, and the other functions of its `mutual` block
    with_it: Vec<GlobalId>,
    /// the definitions on its `unfolding` line, its own or its block's
    line: Vec<GlobalId>,
    /// it stands in a `mutual` block, which carries its marks and its line
    in_a_block: bool,
    /// the other functions of that block, which unfold with it: a call of one is no global's name in `names`
    siblings: Vec<GlobalId>,
    /// it is held to the rule by itself: it is `pub`, and an `abbrev` or `unfoldable`
    shown: bool,
    /// what its body names, each with what the `unfold … in`s around the name open ([`named_in_the_body`])
    names: Vec<(GlobalId, Vec<GlobalId>)>,
    /// what the `unfold … in`s in its body open
    unfolds: Vec<GlobalId>,
}

/// The definitions that are unfolded at a place.
type Open = Arc<Set<GlobalId>>;

/// What a group's functions name in their bodies, each function by the token of its name ([`Scoper::note_definitions`]).
pub(super) type Bodies = Vec<(TokIx, bool, Vec<(GlobalId, Vec<GlobalId>)>, Vec<GlobalId>)>;

/// Every place in the bodies of `clauses`, and in the types and bodies of the functions in their `where` blocks, that names a global ([`Ast::definitions_named`]).
fn named_in_the_body(ast: &Ast, clauses: &[Clause]) -> Vec<(Span, GlobalId, Vec<GlobalId>)> {
    let mut out = Vec::new();
    // (the blocks are gone through by a loop: they nest as deep as a text likes)
    // (a `where`-bound function's type is part of the body that it stands in; the definition's own type is not)
    let mut todo: Vec<(&Ast, &[Clause], Option<TmRef>)> = vec![(ast, clauses, None)];
    while let Some((ast, clauses, ty)) = todo.pop() {
        let roots: Vec<TmRef> = clauses.iter().map(|c| c.body).chain(ty).collect();
        out.append(&mut ast.definitions_named(&roots));
        // (an `open` line of the block is no part of the body: each use is a projection there)
        for w in clauses.iter().flat_map(|c| &c.where_) {
            if let ScopedKind::Function { clauses, ty, .. } = &w.kind {
                todo.push((&w.ast, clauses, Some(*ty)));
            }
        }
    }
    out
}

/// Every name that an `unfold … in` opens in the body that `clauses` are, `where` blocks included, with its place ([`Ast::unfolded_below`]).
fn unfolded_in_the_body(ast: &Ast, clauses: &[Clause]) -> Vec<(Span, GlobalId)> {
    let mut out = Vec::new();
    let mut todo: Vec<(&Ast, &[Clause], Option<TmRef>)> = vec![(ast, clauses, None)];
    while let Some((ast, clauses, ty)) = todo.pop() {
        let roots: Vec<TmRef> = clauses.iter().map(|c| c.body).chain(ty).collect();
        out.append(&mut ast.unfolded_below(&roots));
        for w in clauses.iter().flat_map(|c| &c.where_) {
            if let ScopedKind::Function { clauses, ty, .. } = &w.kind {
                todo.push((&w.ast, clauses, Some(*ty)));
            }
        }
    }
    out
}

/// [`Bodies`] of the group `g`; `private`: a function that is no member of a block is not marked `pub`.
pub(super) fn bodies_of(g: &Scoped, private: bool) -> Bodies {
    let of = |m: &Scoped, private: bool| match &m.kind {
        ScopedKind::Function { name, clauses, .. } => {
            let names = named_in_the_body(&m.ast, clauses);
            let unfolds = unfolded_in_the_body(&m.ast, clauses);
            Some((
                *name,
                private,
                names.into_iter().map(|(_, n, u)| (n, u)).collect(),
                unfolds.into_iter().map(|(_, g)| g).collect(),
            ))
        }
        ScopedKind::Open {
            openee,
            defines: Some(name),
            ..
        } => {
            let names = m.ast.definitions_named(&[*openee]).into_iter();
            let unfolds = m.ast.unfolded_below(&[*openee]).into_iter();
            let names = names.map(|(_, n, u)| (n, u)).collect();
            Some((*name, private, names, unfolds.map(|(_, g)| g).collect()))
        }
        _ => None,
    };
    match &g.kind {
        ScopedKind::Mutual(members) => members.iter().filter_map(|m| of(m, m.private)).collect(),
        _ => of(g, private).into_iter().collect(),
    }
}

/// The name of a declaration, and the terms that other modules see of it if it is `pub`.
fn signature_of(m: &Scoped) -> Option<(TokIx, Vec<TmRef>)> {
    let of = |binders: &[Binder]| binders.iter().map(|b| b.ty).collect::<Vec<TmRef>>();
    let (name, mut roots) = match &m.kind {
        ScopedKind::Function { name, ty, .. } => (*name, vec![*ty]),
        ScopedKind::Data(d) => {
            let mut roots = of(&d.params);
            roots.push(d.ty);
            roots.extend(d.cons.iter().map(|c| c.ty));
            (d.name, roots)
        }
        ScopedKind::Record(r) => {
            let mut roots = of(&r.params);
            roots.push(r.ty);
            let public = (r.fields.iter().zip(&r.field_public)).filter(|(_, public)| **public);
            roots.extend(public.map(|((_, ty), _)| *ty));
            (r.name, roots)
        }
        _ => return None,
    };
    roots.extend(m.modules.iter().flat_map(|(_, binders, _)| of(binders)));
    Some((name, roots))
}

/// What the signatures of the group's private declarations name, each by the token of its name.
pub(super) fn signatures_of(g: &Scoped, private: bool) -> Vec<(TokIx, Vec<GlobalId>)> {
    let members = match &g.kind {
        ScopedKind::Mutual(members) => &members[..],
        _ => std::slice::from_ref(g),
    };
    let named = |m: &Scoped| {
        let (name, roots) = signature_of(m)?;
        let names = m.ast.definitions_named(&roots).into_iter();
        Some((name, names.map(|it| it.1).collect()))
    };
    let members = members.iter().filter(|m| private || m.private);
    members.filter_map(named).collect()
}

/// A private definition that a shown body may not name.
#[derive(Clone, Copy)]
struct Found {
    /// the name in the shown body: the definition's own, or that of the definition through which it is shown
    at: Span,
    item: GlobalId,
    /// the shown definition
    user: TokIx,
    /// the definition in whose body the private one stands, if that is not the shown body itself: a print unfolds it
    through: Option<GlobalId>,
    /// `item` is no private name: an `unfold … in` opens it, and the shown definition's line does not
    by_an_unfold: bool,
}

/// How other modules can come to see a definition's body: the marks on it, or on its `mutual` block.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shown {
    Abbreviation,
    Unfoldable,
    /// `unfoldable abbrev`, which has an `unfolding` line
    Both,
    Bundle,
}

impl Scoper<'_, '_> {
    /// Records what `sealing` says of each of `declared`: one function, or (`block`) the functions of a `mutual` block. Each comes with the token of its name, by which
    /// `bodies` has what its body names.
    pub(super) fn note_definitions(
        &mut self,
        declared: &[(TokIx, GlobalId)],
        sealing: &Sealing,
        block: bool,
        mut bodies: Bodies,
    ) {
        for (tok, g) in declared {
            let on_the_line = sealing.unfolding.iter().map(|(_, on)| *on);
            let others = declared.iter().map(|(_, o)| *o).filter(|other| other != g);
            let body = bodies.iter_mut().find(|(name, ..)| name == tok);
            let (private, names, unfolds) = body.map_or((true, Vec::new(), Vec::new()), |b| {
                (b.1, std::mem::take(&mut b.2), std::mem::take(&mut b.3))
            });
            let noted = Declared {
                abbreviation: !sealing.opaque,
                axiom: sealing.axiom,
                with_it: on_the_line.chain(others).collect(),
                line: sealing.unfolding.iter().map(|(_, on)| *on).collect(),
                in_a_block: block,
                siblings: declared
                    .iter()
                    .map(|(_, o)| *o)
                    .filter(|other| other != g)
                    .collect(),
                shown: !private && (!sealing.opaque || sealing.unfoldable),
                names,
                unfolds,
            };
            self.definitions.insert(*g, noted);
        }
    }

    /// Refuses the group `g`, a function or a `mutual` block, if it is shown and its body, or what its line opens for other modules, names a private definition that is not allowed there.
    /// `private`: the function is not marked `pub`; of a block each member says so for itself. The refusal stands at the first such name and lists them all, of one kind (private names, or `unfold … in`s); of a
    /// block, those that count for the same `pub` member.
    /// The refusal for `unfold … in`s of its own text is left with the group, since it turns on their types.
    pub(super) fn shows_no_private_definition(
        &mut self,
        g: &mut Scoped,
        private: bool,
    ) -> SResult<()> {
        let mut found = Vec::new();
        self.shows_none_of_the_kind(g, private, (false, &mut found))?;
        if let Err(why) = self.shows_none_of_the_kind(g, private, (true, &mut found)) {
            if found.iter().any(|it| it.through.is_some()) {
                return Err(why);
            }
            let first = match &mut g.kind {
                ScopedKind::Mutual(members) => &mut members[0].ast,
                _ => &mut g.ast,
            };
            first.refuse_for_a_form(why, found.iter().map(|it| it.item).collect());
        }
        Ok(())
    }

    /// `all`: for what is found.
    fn shows_none_of_the_kind(
        &mut self,
        g: &Scoped,
        private: bool,
        (by_an_unfold, all): (bool, &mut Vec<Found>),
    ) -> SResult<()> {
        let how = match (g.sealing.opaque, g.sealing.unfoldable) {
            (false, false) => Shown::Abbreviation,
            (false, true) => Shown::Both,
            (true, true) if g.sealing.bundle => Shown::Bundle,
            (true, true) => Shown::Unfoldable,
            (true, false) => return Ok(()),
        };
        let open = self.open_where_these_are(g.sealing.unfolding.iter().map(|(_, on)| *on));
        let open = Arc::new(open);
        let mut found: Vec<Found> = Vec::new();
        let (block, first) = match &g.kind {
            ScopedKind::Function { .. } if private => return Ok(()),
            ScopedKind::Function { name, clauses, .. } => {
                self.private_definitions_in(&g.ast, clauses, &open, *name, &mut found);
                (false, *name)
            }
            ScopedKind::Mutual(members) => {
                // (The block unfolds as a whole. So whoever unfolds a `pub` member sees the private members' bodies too: those count for the first `pub` one.)
                let name_of = |m: &Scoped| match &m.kind {
                    ScopedKind::Function { name, .. } => Some(*name),
                    _ => None,
                };
                let Some(first) = members.iter().filter(|m| !m.private).find_map(name_of) else {
                    return Ok(());
                };
                for m in members {
                    if let ScopedKind::Function { name, clauses, .. } = &m.kind {
                        let user = if m.private { first } else { *name };
                        self.private_definitions_in(&m.ast, clauses, &open, user, &mut found);
                    }
                }
                (true, first)
            }
            _ => return Ok(()),
        };
        // (Whoever unfolds it unfolds what its line names, and can write the `pub` ones among those, whether the body names them or not.)
        let (mut names, mut met) = (Vec::new(), Set::new());
        for &(at, on) in (g.sealing.unfolding.iter()).filter(|_| g.sealing.unfoldable) {
            let mut todo = vec![on];
            while let Some(item) = todo.pop() {
                let Some(d) = self.definitions.get(&item).filter(|_| met.insert(item)) else {
                    continue;
                };
                todo.extend(&d.with_it);
                if !self.private_globals.contains(&item) {
                    names.push((at, item, open.clone()));
                }
            }
        }
        self.goes_through(names.into_iter(), &open, first, &mut found);
        found.retain(|f| f.by_an_unfold == by_an_unfold);
        all.clone_from(&found);
        found.retain(|f| f.through != Some(f.item));
        found.sort_by_key(|f| (f.at.start, f.at.end));
        let Some(&Found { at, user, .. }) = found.first() else {
            return Ok(());
        };
        let mut items: Vec<(GlobalId, Option<GlobalId>)> = Vec::new();
        for f in &found {
            if f.user == user && !items.iter().any(|(item, _)| *item == f.item) {
                items.push((f.item, f.through));
            }
        }
        if by_an_unfold {
            return self.finds(
                at,
                Finding::UnfoldInAShownBodyOpensMoreThanTheLine {
                    opened: self.shown_items(&items),
                    shown: self.shown_definition(user, how, block),
                },
            );
        }
        let has_a_line = !g.sealing.unfolding.is_empty();
        // (a line seals an `abbrev` that has none, and it helps only a definition that has a body)
        let definitions = (items.iter()).all(|(g, _)| {
            self.globals.get(*g).kind == GlobalKind::Def
                && !self.definitions.get(g).is_some_and(|d| d.axiom)
        });
        // (An `abbrev` with a line of its own does not unfold everywhere, and a function of a block or an axiom cannot be an `abbrev`: there the advice would lead nowhere.)
        let plain = |g: &GlobalId| {
            (self.definitions.get(g))
                .is_some_and(|d| d.line.is_empty() && !d.in_a_block && !d.axiom)
        };
        let may_be_abbreviations = items.iter().all(|(g, _)| plain(g));
        let [behind, in_signatures] = [Some(&open), None].map(|it| self.further(&items, user, it));
        self.finds(
            at,
            Finding::PrivateInAShownBody {
                private: self.shown_items(&items),
                shown: self.shown_definition(user, how, block),
                may_be_abbreviations,
                may_go_on_the_line: definitions && (how != Shown::Abbreviation || has_a_line),
                behind,
                in_signatures,
            },
        )
    }

    /// What of this file would be refused next, and so on, if `items` were unfolded beside `open`, or with no `open` were marked `pub`. It stops past [`MOST_FURTHER`].
    fn further(
        &mut self,
        items: &[(GlobalId, Option<GlobalId>)],
        user: TokIx,
        open: Option<&Open>,
    ) -> Vec<ShownItem> {
        self.leaving_no_mark(|s| {
            let mut all = Vec::from_iter(items.iter().map(|it| it.0));
            let (nothing, at, mut from) = (Arc::new(Set::new()), Span::default(), 0);
            while from < all.len() && all.len() - items.len() <= MOST_FURTHER {
                let (new, mut found) = (all[from..].to_vec(), Vec::new());
                from = all.len();
                let (open, names) = match open {
                    Some(open) => (s.with(open, &all), new),
                    None => {
                        let stated = new.iter().filter_map(|g| s.stated.get(g));
                        (Arc::clone(&nothing), stated.flatten().copied().collect())
                    }
                };
                let names = names.into_iter().map(|g| (at, g, open.clone()));
                s.goes_through(names, &open, user, &mut found);
                found.retain(|it| !it.by_an_unfold && s.private_globals.contains(&it.item));
                let mut met = all.iter().copied().collect::<Set<_>>();
                all.extend(found.iter().map(|it| it.item).filter(|it| met.insert(*it)));
            }
            let more = all[items.len()..].iter().take(MOST_FURTHER + 1);
            s.shown_items(&Vec::from_iter(more.map(|&g| (g, None))))
        })
