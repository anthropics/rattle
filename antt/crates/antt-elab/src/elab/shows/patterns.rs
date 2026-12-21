







                            (*con, *pats) = (its.clone(), std::mem::take(under));
                            ..
                            con: its,
                            pats: under,
                            todo.extend(pats.iter_mut().map(pattern_of));
                            todo.push((None, pats));
                        (self.arguments_of_patterns).push((self.binder_id(*x), it.def, place));
                        groups.extend(&clause.where_);
                        groups.extend(&mut clause.where_);
                        if let ClauseLhs::Patterns { pats, .. } = &clause.lhs {
                        if let ClauseLhs::Patterns { pats, .. } = &mut clause.lhs {
                        if let Pat::Con {
                        let mut whole = write_out(g, *con_span, pats)?;
                        {
                        }
                        }
                        }
                        } = &mut whole
                    ..
                    con,
                    con_span,
                    for clause in clauses {
                    for clause in clauses {
                    if let Pat::Var(x) | Pat::Hyp(x, _) = arg.pattern() {
                    if let PatHead::Def(g) = *con {
                    let fields = |c| &el.seen.row(c).telescope[..];
                    let tk = Toks::new(el.src, el.toks);
                    name_the_fields((&con, span), &mut pats, tk, &fields);
                    Pat::Con { con, pats, .. } => todo.push((Some(con), pats)),
                    Pat::Tuple(parts) | Pat::Record(.., parts) => within.extend(parts),
                    Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => {}
                    pats,
                    todo.extend(pats.iter_mut().map(pattern_of));
                    }
                    }
                    }
                    }
                && let Some(it) = self.known(g).cloned()
                *p = write_out(*g, *span, pats)?;
                _ => {}
                _ => {}
                con: PatHead::Con(Vec::new()),
                con: PatHead::Def(g),
                for ((place, _), arg) in places.zip(pats) {
                for Case {
                if let Some(el) = read_by {
                let (con, under) = (PatHead::Con(vec![*con]), last(fields.len()));
                let arguments = it.takes() as u32;
                let mut pats = under.into_iter().map(ArgPat::Explicit).collect();
                let no_hypothesis = |ps: &Vec<Pat>| !ps.iter().any(|p| matches!(p, Pat::Hyp(..)));
                let places = it.given.iter().enumerate().filter(|it| *it.1);
                let Tm::Elim { cases, .. } = tm else { continue };
                let Tm::Elim { cases, .. } = tm else { continue };
                match p {
                Pat::Con { con, span, pats }
                Pat::Con { pats, .. } => todo.extend(pats.iter_mut().map(pattern_of)),
                Pat::Tuple(parts) | Pat::Record(.., parts) => todo.extend(parts),
                Pat::Tuple(Some(last(*n)).filter(no_hypothesis)?)
                Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => {}
                pats,
                pats: Vec::new(),
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Mutual(members) => groups.extend(members),
                ScopedKind::Mutual(members) => groups.extend(members),
                self.no_pattern(g, at, NoPattern::Takes { arguments })
                span,
                span,
                todo.extend(cases.iter().map(|it| (Some(&it.con), &it.pats[..])));
                unknown.insert(self.what_it_stands_for(&cx, st, g, at)?);
                {
                }
                }
                }
                }
                }
                }
                } in cases
            .and_then(|args| at_these(&it.parts, args, (at, Some(self))))
            .map(|whole| written_from(g, whole, at))
            .ok_or_else(|| {
            ArgPat::Explicit(p) => Some(Some(std::mem::replace(p, Pat::Tuple(Vec::new())))),
            ArgPat::Named(..) => None,
            for tm in ast.terms() {
            for tm in ast.terms_mut() {
            if let Entry::Vacant(unknown) = known.entry(g) {
            if let Pat::Con {
            if let Some(&PatHead::Def(g)) = head
            let mut within = Vec::from_iter(pats.iter().map(ArgPat::pattern));
            match kind {
            match kind {
            match p {
            None => Vec::new(),
            Part::Again(_) => Pat::Tuple(Vec::new()),
            Part::Argument(k) => args[*k].take().expect("each once"),
            Part::Con(_, con, fields) => {
            Part::Tuple(0) if opens => Pat::Con {
            Part::Tuple(n) => {
            self.at_its_arguments((g, &known[&g]), at, pats)
            Some(c) => self.guard_of(c),
            while let Some(p) = within.pop() {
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
            } = p
            })
            },
        && !its.is_empty()
        && let PatHead::Con(its) = con
        &self,
        (args.filter(|args| args.len() == it.takes()))
        (g, it): (GlobalId, &StandsFor),
        *con = PatHead::As(g, std::mem::take(its));
        // (the longer first, and else by name: ids go by the order in which modules came in)
        at: Span,
        cx: &Cx,
        done.push(made);
        group: &Scoped,
        known.sort_by_cached_key(|it| (std::cmp::Reverse(it.parts.len()), name(it)));
        let (mut groups, mut todo) = (vec![&mut whole], Vec::new());
        let (mut groups, mut todo) = (vec![group], Vec::new());
        let args: Option<Vec<_>> = pats.drain(..).map(explicit).collect();
        let cx = self.under_symbols(cx, st, &mut guard).unwrap_or(cx.clone());
        let explicit = |p: ArgPat| match &mut { p } {
        let guard = |&(_, g)| match self.seen.row(g).opens_by() {
        let made = match part {
        let mut guard = Vec::from_iter(line.iter().flat_map(guard));
        let mut known: BTreeMap<GlobalId, StandsFor> = BTreeMap::new();
        let mut known: Vec<StandsFor> = known.into_values().collect();
        let mut last = |n: usize| done.drain(done.len() - n..).rev().collect::<Vec<_>>();
        let mut whole = group.clone();
        let mut write_out = |g: GlobalId, at: Span, pats: &mut Vec<ArgPat>| -> EResult<Pat> {
        let name = |it: &StandsFor| self.def_read(it.def).map(|def| def.name.to_string());
        line: &[(Span, GlobalId)],
        mut self,
        Ok((whole, known.into()))
        pats: &mut Vec<ArgPat>,
        return whole;
        st: &mut Reader<'_, '_>,
        while let Some((head, pats)) = todo.pop() {
        while let Some(p) = todo.pop() {
        while let Some(Scoped { ast, kind, .. }) = groups.pop() {
        while let Some(Scoped { ast, kind, .. }) = groups.pop() {
        }
        }
        }
        }
        };
        };
        };
        };
    (span, read_by): (Span, Option<&Elab<'_>>),
    ) -> EResult<Pat> {
    ) -> EResult<WrittenOut> {
    /// `group` with each pattern that a definition heads written out. `line`: what it unfolds.
    /// Notes the variables that the patterns of `group`, as written, bind for arguments of definitions.
    done.pop()
    fn at_its_arguments(
    for part in parts.iter().rev() {
    if let Pat::Con { con, .. } = &mut whole
    let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = p;
    let (con, pats) = (PatHead::As(g, Vec::new()), vec![ArgPat::Explicit(whole)]);
    let (mut done, opens): (Vec<Pat>, _) = (Vec::new(), read_by.is_some());
    mut args: Vec<Option<Pat>>,
    p
    parts: &[Part],
    Pat::Con { con, span, pats }
    pub(crate) fn note_the_arguments_in(&mut self, group: &Scoped) {
    pub(crate) fn with_patterns_written_out(
    {
    }
    }
    }
    }
    }
) -> Option<Pat> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A group's text with each pattern that a definition heads written out, as the compiler of matches reads it.
/// `parts` at `args`, with its constructors at `span`; `None` if an `(x → h)` would stand in a tuple. `read_by`: who will read a clause's body under it. Then an empty record in the value is matched as one,
/// `whole`, marked as what `g` was written out to: at its constructor, or, if it has none, by a node round it at `span`.
/// and the fields in `⦃ ⦄` are named; else they are blanks.
fn pattern_of(p: &mut ArgPat) -> &mut Pat {
impl Elab<'_> {
pub(crate) fn written_from(g: GlobalId, mut whole: Pat, span: Span) -> Pat {
pub(super) fn at_these(
use crate::ast::{ArgPat, Case, GlobalId, Pat, PatHead, Tm};
use crate::matter::scope::NoPattern;
use crate::scope::{ClauseLhs, Scoped, ScopedKind, Toks};
use crate::session::instances::name_the_fields;
use crate::span::Span;
use std::collections::btree_map::Entry;
use std::collections::BTreeMap;
use super::error::EResult;
use super::kcx::Reader;
use super::written_out::{Part, StandsFor, WrittenOut};
use super::{Cx, Elab};
}
}
}
}
