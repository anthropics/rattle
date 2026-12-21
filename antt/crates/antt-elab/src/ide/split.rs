// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The case split at a hole. antt is asked about the text with `elim x [ ]` for the hole, and its refusal lists the cases that are to be written.

use super::{SidesOf, Surface, SurfaceAnalysis, recovery};
use crate::elab::error::ElabError;
use crate::matter::matches::{Missing, Skeleton, SkeletonHolds};
use crate::matter::overlapping_clauses::Finding::MatchOverlap;
use crate::matter::{Matter, NamedItem, missing_cases::Finding};
use crate::report::{Goal, Obligation};
use crate::session::Checked;
use std::collections::BTreeSet;
use std::ops::Range;

/// `text` is to stand in the place of `span`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Edit {
    pub span: antt_ide::Span,
    pub text: String,
}

impl Edit {
    /// Where `text` stands once the edit is made.
    pub(super) fn written(&self) -> Range<u32> {
        self.span.start..self.span.start + self.text.len() as u32
    }

    /// The first error that `checked`, a check with the edit made, has in what it wrote or in the declaration around that.
    pub(super) fn refused<'c>(&self, checked: &'c Checked) -> Option<&'c ElabError> {
        refused_at(&self.written(), checked)
    }
}

/// In words, the first blank that `checked` reports as unsolved in the text `new` that fills a hole, or among those that waited for its `goals`.
pub(super) fn left_open(new: &Range<u32>, goals: &[Goal], checked: &Checked) -> Option<String> {
    let its = checked.decls.iter().rfind(|d| d.span.start <= new.start);
    let waited = |open: &&Obligation| {
        (goals.iter().flat_map(|g| &g.decides)).any(|it| it.origin.describe == open.origin.describe)
    };
    let mut all = checked.decls.iter().flat_map(|d| &d.obligations);
    let open = (all.find(|it| new.contains(&it.span.start)))
        .or_else(|| its?.obligations.iter().find(waited))?;
    let write = (open.decided_by.first())
        .map_or("it out, or state the type first".to_owned(), |it| {
            format!("`{}`, where ▢ has type `{}`", it.edit, it.slot_type.glued)
        });
    let what = &open.origin.describe;
    Some(format!(
        "this edit leaves {what} undetermined. Write {write}"
    ))
}

/// [`Edit::refused`], of an edit that wrote `new`.
pub(super) fn refused_at<'c>(new: &Range<u32>, checked: &'c Checked) -> Option<&'c ElabError> {
    let its = checked.decls.iter().rfind(|d| d.span.start <= new.start);
    let all = checked.decls.iter().flat_map(|d| &d.errors);
    (checked.stopped.iter())
        .chain(its.into_iter().flat_map(|d| &d.errors))
        .chain(all.filter(|e| new.contains(&e.span.start)))
        .next()
}

/// `text` with `edits` made, which are sorted and disjoint, and where each then stands.
pub(super) fn with_edits(text: &str, edits: &[Edit]) -> (String, Vec<Range<u32>>) {
    let (mut all, mut written, mut end) = (String::new(), Vec::new(), 0);
    for edit in edits {
        all += &text[end..edit.span.start as usize];
        written.push(all.len() as u32..(all.len() + edit.text.len()) as u32);
        all += &edit.text;
        end = edit.span.end as usize;
    }
    (all + &text[end..], written)
}

/// How often antt is asked for the cases that are still missing.
const ROUNDS: usize = 16;

/// What the cases replace.
#[derive(Clone, Copy, PartialEq)]
enum Form {
    /// the clause whose right side the hole is
    Clauses,
    /// the case of an `elim` whose value the hole is
    Cases,
    /// the hole, as an `elim`
    Elim,
}

impl Surface {
    /// The edit that matches on `variable` at the hole that touches `offset`. Where the hole is the whole right side of a clause, or of a case of an `elim`, that
    /// binds `variable`, that is replaced by one for each case; else the hole is replaced by an `elim`. `seen` is this front end's analysis of `text`. It
    /// mostly costs two checks, the last of the edited text, and one more for each case that a clause above takes. `Err`: why there is none, in words.
    pub fn split(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
        variable: &str,
    ) -> Result<Edit, String> {
        let cannot = |why: &str| format!("can't split `{variable}`: {why}");
        let hole = seen.written_hole_at(offset).map_err(|why| cannot(&why))?.0;
        if seen.is_in_a_probe(hole) {
            return Err(cannot(super::IN_A_PROBE));
        }
        let plain = recovery::without_comments(text);
        let written = &text[hole.start as usize..hole.end as usize];
        let around = seen.sides_of(&plain, hole);
        let right = around.map_or(hole, |it| it.right);
        let (from, to) = (right.start as usize, right.end as usize);
        let left = around.map_or(from, |it| it.left as usize)..from;
        let binds = (seen
            .bound
            .iter()
            .filter(|it| it.is_a_variable && it.name == variable))
        .map(|it| it.at as usize)
        .find(|at| left.contains(at));
        let form = match around.map(|it| it.of).filter(|_| binds.is_some()) {
            Some(SidesOf::Clause) => Form::Clauses,
            Some(SidesOf::Case) => Form::Cases,
            Some(SidesOf::ClauseWithWhere) => {
                return Err(cannot(
                    "this clause has a `where` block. Write the cases by hand",
                ));
            }
            None => Form::Elim,
        };
        let elim = |cases: &str| match around {
            Some(_) => format!("elim {variable} [{cases} ]"),
            None => format!("(elim {variable} [{cases} ])"),
        };
        let begins = if form == Form::Elim { from } else { left.start };
        if text[begins..to] != plain[begins..to] {
            return Err(cannot(
                "a comment in this clause would be lost. Move it first",
            ));
        }
        // (what the left side writes before and after the variable)
        let beside = binds.map_or(("", ""), |at| {
            let after = plain[at + variable.len()..from].trim_end();
            let after = after.trim_end_matches(['=', '↦']).trim_end();
            (&plain[left.start..at], after)
        });
        if form == Form::Cases && beside.1.trim_start().starts_with('→') {
            return Err(cannot(
                "its induction hypothesis is named. Remove the `→` and that name first, or write the cases by hand",
            ));
        }
        let names = seen.names_at(hole.start);
        if names.contains(&(variable.to_owned(), antt_ide::TokenKind::Constructor)) {
            return Err(cannot("it's a constructor. Split a variable instead"));
        }
        let mut taken = BTreeSet::from_iter(names.into_iter().map(|it| it.0));
        taken.remove(variable);
        // (`?a` is copied as `?`, without its name)
        let again = if written.starts_with('?') {
            "?"
        } else {
            written
        };
        let mut edit = Edit {
            span: antt_ide::Span::new(from, to),
            text: elim(""),
        };
        let before = &plain[plain[..begins].rfind('\n').map_or(0, |it| it + 1)..begins];
        let (sign, next) = match form {
            Form::Clauses => ("=", format!("\n{before}")),
            // (on lines of their own, if this case has one)
            Form::Cases if before.trim() == "|" => ("↦", format!("\n{before}")),
            Form::Cases | Form::Elim => ("↦", " | ".to_owned()),
        };
        let (mut lefts, mut sides) = (BTreeSet::new(), Vec::<String>::new());
        let (mut split, mut above) = (Vec::<(Skeleton, usize)>::new(), false);
        // (the case of a path constructor is listed once those before it are there)
        for round in 0..ROUNDS {
            let checked = self
                .check((path, text), &edit)
                .map_err(|why| cannot(&why))?;
            let Some(error) = edit.refused(&checked) else {
                return Ok(edit);
            };
            let had = sides.len();
            let (cases, of_the_probe) = match error.message.matter() {
                Some(Matter::MissingCases(finding)) => match &**finding {
                    Finding::MatchElimWithNoCasesIsMissingACase { cases, .. } => {
                        (&cases[..], round == 0)
                    }
                    Finding::MatchMissingCase { cases, .. } => (&cases[..], false),
                    _ => (&[][..], false),
                },
                // (a clause above takes one of the cases)
                Some(Matter::OverlappingClauses(finding)) if form != Form::Elim => {
                    let MatchOverlap { clauses, .. } = &**finding;
                    let mut at = begins;
                    sides.retain(|side| {
                        let its = at as u32;
                        at += side.len() + next.len();
                        !(clauses[0].at.start < begins as u32 && clauses[1].at.start == its)
                    });
                    (&[][..], false)
                }
                _ => (&[][..], false),
            };
            let here = edit.written().contains(&error.span.start);
            // (If a clause above matches on `x`, antt checks `elim x [ ]` as a term in each case that this clause covers, and lists the constructors for the first.)
            let alone = of_the_probe && here && cases.iter().all(|it| it.split.is_none());
            above |= alone && form != Form::Elim;
            let taken_above = matches!(
                error.message.matter(),
                Some(Matter::OverlappingClauses(_) | Matter::UnreachableClause(_))
            );
            if above
                && (alone && !are_all(cases, &checked.globals) || taken_above && sides.len() == had)
            {
                return Err(cannot(
                    "a clause above or an index already fixes part of its value. Write the cases by hand",
                ));
            }
            let of_clauses = form == Form::Clauses && !alone;
            if form == Form::Elim && !here
                || cases.iter().any(|it| it.case.head.is_some() != of_clauses)
            {
                return Err(cannot(&crate::report::abridged(&error.words())));
            }
