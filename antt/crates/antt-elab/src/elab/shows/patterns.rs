// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group's text with each pattern that a definition heads written out, as the compiler of matches reads it.

use super::error::EResult;
use super::kcx::Reader;
use super::written_out::{Part, StandsFor, WrittenOut};
use super::{Cx, Elab};
use crate::ast::{ArgPat, Case, GlobalId, Pat, PatHead, Tm};
use crate::matter::scope::NoPattern;
use crate::scope::{ClauseLhs, Scoped, ScopedKind, Toks};
use crate::session::instances::name_the_fields;
use crate::span::Span;
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

impl Elab<'_> {
    /// `group` with each pattern that a definition heads written out. `line`: what it unfolds.
    pub(crate) fn with_patterns_written_out(
        mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        group: &Scoped,
        line: &[(Span, GlobalId)],
    ) -> EResult<WrittenOut> {
        let guard = |&(_, g)| match self.seen.row(g).opens_by() {
            Some(c) => self.guard_of(c),
            None => Vec::new(),
        };
        let mut guard = Vec::from_iter(line.iter().flat_map(guard));
        let cx = self.under_symbols(cx, st, &mut guard).unwrap_or(cx.clone());
        let mut known: BTreeMap<GlobalId, StandsFor> = BTreeMap::new();
        let mut write_out = |g: GlobalId, at: Span, pats: &mut Vec<ArgPat>| -> EResult<Pat> {
            if let Entry::Vacant(unknown) = known.entry(g) {
                unknown.insert(self.what_it_stands_for(&cx, st, g, at)?);
            }
            self.at_its_arguments((g, &known[&g]), at, pats)
        };
        let mut whole = group.clone();
        let (mut groups, mut todo) = (vec![&mut whole], Vec::new());
        while let Some(Scoped { ast, kind, .. }) = groups.pop() {
            for tm in ast.terms_mut() {
                let Tm::Elim { cases, .. } = tm else { continue };
                for Case {
                    con,
                    con_span,
                    pats,
                    ..
                } in cases
                {
                    if let PatHead::Def(g) = *con {
                        let mut whole = write_out(g, *con_span, pats)?;
                        if let Pat::Con {
                            con: its,
                            pats: under,
                            ..
                        } = &mut whole
                        {
                            (*con, *pats) = (its.clone(), std::mem::take(under));
                        }
                    }
                    todo.extend(pats.iter_mut().map(pattern_of));
                }
            }
            match kind {
                ScopedKind::Function { clauses, .. } => {
                    for clause in clauses {
                        if let ClauseLhs::Patterns { pats, .. } = &mut clause.lhs {
                            todo.extend(pats.iter_mut().map(pattern_of));
                        }
                        groups.extend(&mut clause.where_);
                    }
                }
                ScopedKind::Mutual(members) => groups.extend(members),
                _ => {}
            }
        }
        while let Some(p) = todo.pop() {
            if let Pat::Con {
                con: PatHead::Def(g),
                span,
                pats,
            } = p
            {
                *p = write_out(*g, *span, pats)?;
            }
            match p {
                Pat::Con { pats, .. } => todo.extend(pats.iter_mut().map(pattern_of)),
                Pat::Tuple(parts) | Pat::Record(.., parts) => todo.extend(parts),
                Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => {}
            }
        }
        // (the longer first, and else by name: ids go by the order in which modules came in)
        let mut known: Vec<StandsFor> = known.into_values().collect();
        let name = |it: &StandsFor| self.def_read(it.def).map(|def| def.name.to_string());
        known.sort_by_cached_key(|it| (std::cmp::Reverse(it.parts.len()), name(it)));
        Ok((whole, known.into()))
    }

    /// Notes the variables that the patterns of `group`, as written, bind for arguments of definitions.
    pub(crate) fn note_the_arguments_in(&mut self, group: &Scoped) {
        let (mut groups, mut todo) = (vec![group], Vec::new());
        while let Some(Scoped { ast, kind, .. }) = groups.pop() {
            for tm in ast.terms() {
                let Tm::Elim { cases, .. } = tm else { continue };
                todo.extend(cases.iter().map(|it| (Some(&it.con), &it.pats[..])));
            }
            match kind {
                ScopedKind::Function { clauses, .. } => {
