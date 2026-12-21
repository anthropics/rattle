// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fills holes. antt never solves a hole, so each query checks the text with `_` or a call of `search` in the hole's place, and mostly reads the term off a `let`.

use super::split::{fresh, left_open, refused_at, with_edits};
use super::{
    Edit, Surface, SurfaceAnalysis, in_the_hole, recovery, refine::outside_quotes, refine::parts,
};
use crate::report::{ConstraintRef, Goal, abridged};
use crate::session::Checked;
use crate::span::Span;
use std::ops::Range;

/// What antt finds with `_` in the place of holes ([`Surface::constraints`]). A hole is shown by its number, as in a goal.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Constraints {
    /// each hole whose `_` is solved, whole or in part, with the term, which may not check if written there
    pub solved: Vec<(antt_ide::Span, String)>,
    /// the comparisons that wait, in the text's order ([`crate::report::constraint_text`] words one)
    pub waiting: Vec<ConstraintRef>,
    /// each written `_`, omitted argument or level that stays open, with the number by which this answer shows it in its declaration
    pub blanks: Vec<(antt_ide::Span, String)>,
}

/// How often one edit of each refused declaration is given up, before all of its edits are.
const ROUNDS: usize = 5;

impl Surface {
    /// What antt finds for the holes of the declaration whose hole touches `offset`, or of all declarations if no hole does. `seen` is this front end's analysis of `text`. A hole where the text that shows `_` is refused stays a hole; the one at `offset` is then asked about by itself.
    /// It costs one check, or about seven if some are refused.
    pub fn constraints(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Constraints, String> {
        let declaration = |goals: &[Goal]| Some(goals.first()?.id.rsplit_once("/?")?.0.to_owned());
        let here = seen.hole_at(offset);
        if here.is_none() && seen.touches_a_hole(text, offset) {
            return Err(super::NO_HOLE.to_owned());
        }
        let is_asked = |(at, goals): &&(Span, Vec<Goal>)| {
            here.is_none_or(|here| declaration(&here.1) == declaration(goals))
                && !(seen.aside.contains(at) || seen.is_in_a_probe(*at))
        };
        let plain = recovery::without_comments(text);
        let (name, beside) = (free_name(seen, "it"), free_name(seen, "to_show_it"));
        let blank = |(hole, goals): &(Span, Vec<Goal>)| Edit {
            span: (*hole).into(),
            text: shown((&name, &beside), &plain, (*hole, goals), "_"),
        };
        let mut edits = Vec::from_iter(seen.goals.iter().filter(is_asked).map(blank));
        let (checked, written) = self.as_many((path, text), &mut edits)?;
        if let Some(stop) = &checked.stopped {
            return Err(abridged(&stop.words()));
        }
        let back = |place: Span| {
            let one = |at: u32, within: fn(antt_ide::Span) -> u32| {
                let Some(last) = written.partition_point(|it| it.start <= at).checked_sub(1) else {
                    return at;
                };
                let (now, was) = (&written[last], edits[last].span);
                match at.checked_sub(now.end) {
                    Some(past) => was.end + past,
                    None if at == now.start => was.start,
                    None => within(was),
                }
            };
            let (start, end) = (one(place.start, |it| it.start), one(place.end, |it| it.end));
            Span { start, end }
        };
        let declared = |at: u32| checked.decls.iter().rposition(|d| back(d.span).start <= at);
        let mut found = Constraints::default();
        for d in &checked.decls {
            let its = declared(back(d.span).start);
            if here.is_some_and(|here| declared(here.0.start) != its) {
                continue;
            }
            if let (Some(error), Some(_)) = (d.errors.first(), here) {
                return Err(abridged(&error.words()));
            }
            let open = || (d.goals.iter().flat_map(|g| &g.decides)).chain(&d.obligations);
            // (the number of the hole in whose place the blank `mark` stands)
            let of_a_hole = |mark: &str| {
                let at = open().find(|it| it.id == mark)?.span;
                let k = (edits.iter().zip(&written)).position(|(edit, now)| {
                    edit.text.find(" = _ ").map(|it| now.start + it as u32 + 3) == Some(at.start)
                })?;
                let id = &seen.hole_at(edits[k].span.start)?.1.first()?.id;
                Some(id.rsplit('/').next()?.split('.').next()?.to_owned())
            };
            for it in open() {
                if !written.iter().any(|now| now.contains(&it.span.start)) {
                    found.blanks.push((back(it.span).into(), it.id.clone()));
                }
                found
                    .waiting
                    .extend(it.constraints.iter().map(|it| ConstraintRef {
                        lhs: with_marks_as(&it.lhs, &of_a_hole),
                        rhs: with_marks_as(&it.rhs, &of_a_hole),
                        site: back(it.site),
                        ..it.clone()
                    }));
            }
            for (edit, now) in edits.iter().zip(&written) {
                let Some(value) = value(&d.goals, &name, (edit, now)) else {
                    continue;
                };
                let own = |head: &str| {
                    (open().find(|it| it.id == head)).is_some_and(|it| now.contains(&it.span.start))
                };
                if !value.split(' ').next().is_some_and(own) {
                    found
                        .solved
                        .push((edit.span, with_marks_as(&value, &of_a_hole)));
                }
            }
        }
        // (a `let` is refused as the argument of a recursive call)
        if let Some((hole, _)) = here.filter(is_asked)
            && edits.iter().all(|it| it.span != (*hole).into())
        {
            let term = self.of_a_blank_for((path, text), *hole);
            (found.solved).extend(
                term.filter(|it| is_whole(it))
                    .map(|it| ((*hole).into(), it)),
            );
        }
        found.solved.sort();
        found.waiting.sort_by_key(|it| it.site);
        found.waiting.dedup();
        found.blanks.sort();
        found.blanks.dedup();
        Ok(found)
    }

    /// The edits that fill the empty hole that touches `offset`, or each empty hole if none does, with what antt puts for a `_` in its place. They were accepted in one check. It costs the checks of
    /// [`Self::constraints`], and as many again at most. `Err`: why there is none, in words.
    pub fn solve(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Vec<Edit>, String> {
        let here = seen
            .hole_at(offset)
            .map(|_| seen.hole_to_fill(text, offset));
        let here = here.transpose()?;
        if here.as_ref().is_some_and(|it| !it.2.is_empty()) {
            return Err("the text in this hole would be lost. Empty the hole first".to_owned());
        }
        let plain = recovery::without_comments(text);
        let fills = |(span, term): (antt_ide::Span, String)| {
            let hole = Span::new(span.start as usize, span.end as usize);
            let wanted = here.as_ref().is_none_or(|it| it.0 == hole);
            let text = (wanted && in_the_hole(text, hole).is_empty() && is_whole(&term))
                .then(|| seen.written_for(&plain, hole, &term, true))?;
            Some(Edit { span, text })
        };
        let solved = self.constraints((path, text), seen, offset)?.solved;
        let mut edits = Vec::from_iter(solved.into_iter().filter_map(fills));
        match (&here, &edits[..]) {
            (Some(_), []) => return Err("antt can't determine this hole's term yet".to_owned()),
            (Some(here), [one, ..]) => drop(self.accepted((path, text), (one, here.1))?),
            (None, []) => {}
            (None, _) => {
                let (checked, written) = self.as_many((path, text), &mut edits)?;
