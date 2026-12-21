













                        ..it.clone()
                        .filter(|j| refused[*j] == refused[k])
                        .min_by_key(far)
                        .push((edit.span, with_marks_as(&value, &of_a_hole)));
                        .solved
                        lhs: with_marks_as(&it.lhs, &of_a_hole),
                        rhs: with_marks_as(&it.rhs, &of_a_hole),
                        site: back(it.site),
                    (0..written.len())
                    (now.start.saturating_sub(error.end)).max(error.start.saturating_sub(now.end))
                    (open().find(|it| it.id == head)).is_some_and(|it| now.contains(&it.span.start))
                    .extend(it.constraints.iter().map(|it| ConstraintRef {
                    .iter()
                    .map(|it| ((*hole).into(), it)),
                    .map(|it| Some(refused_at(it, &checked)?.span)),
                    .waiting
                    continue;
                    edit.text.find(" = _ ").map(|it| now.start + it as u32 + 3) == Some(at.start)
                    found
                    found.blanks.push((back(it.span).into(), it.id.clone()));
                    let (now, error) = (&written[*j], refused[*j].unwrap_or_default());
                    None => within(was),
                    None if at == now.start => was.start,
                    return at;
                    self.check_with(text, edits, self.options.allow_holes)?
                    Some(past) => was.end + past,
                    }));
                && !(seen.aside.contains(at) || seen.is_in_a_probe(*at))
                .find_map(|d| value(&d.goals, &name, (&edit, &edit.written()))),
                .then(|| seen.written_for(&plain, hole, &term, true))?;
                checked => checked?,
                continue;
                edits.retain(|_| open.next() == Some(None));
                Err(_) if edits.is_empty() => {
                found
                if !value.split(' ').next().is_some_and(own) {
                if !written.iter().any(|now| now.contains(&it.span.start)) {
                let (checked, written) = self.as_many((path, text), &mut edits)?;
                let (now, was) = (&written[last], edits[last].span);
                let at = open().find(|it| it.id == mark)?.span;
                let far = |j: &usize| {
                let id = &seen.hole_at(edits[k].span.start)?.1.first()?.id;
                let k = (edits.iter().zip(&written)).position(|(edit, now)| {
                let mut open = written.iter().map(|it| left_open(it, &[], &checked));
                let nearest = || {
                let own = |head: &str| {
                let Some(last) = written.partition_point(|it| it.start <= at).checked_sub(1) else {
                let Some(value) = value(&d.goals, &name, (edit, now)) else {
                match at.checked_sub(now.end) {
                refused[k].is_some() && (gives_up || nearest() == Some(k))
                return Err(abridged(&error.words()));
                return Ok((checked, written));
                Some(id.rsplit('/').next()?.split('.').next()?.to_owned())
                term.filter(|it| is_whole(it))
                written
                }
                }
                }
                }
                })?;
                };
                };
                };
                };
                };
            && edits.iter().all(|it| it.span != (*hole).into())
            (found.solved).extend(
            (None, []) => {}
            (None, _) => {
            (Some(_), []) => return Err("antt can't determine this hole's term yet".to_owned()),
            (Some(here), [one, ..]) => drop(self.accepted((path, text), (one, here.1))?),
            );
            );
            .any(|at| !seen.names_at(*at).contains(&tactic));
            .bytes()
            .chars()
            .chars()
            .count();
            .count();
            .hole_at(offset)
            .is_none_or(|c| " ([{⦃".contains(c))
            .last()
            .map(|_| seen.hole_to_fill(text, offset));
            .next()
            .rsplit('\n')
            .take_while(u8::is_ascii_digit)
            .unwrap_or_default()
            // (a refusal that quotes the `let` is about text that nobody wrote)
            // (the number of the hole in whose place the blank `mark` stands)
            all = all + &term[end..at] + &new;
            edits.and_then(|mut it| it.pop()).ok_or(why)
            edits.retain(|_| stays.next() == Some(true));
            end = at + 1 + digits;
            Err(_) => None,
            Err(why) if !why.contains(&beside) => return solved(why),
            for (edit, now) in edits.iter().zip(&written) {
            for it in open() {
            here.is_none_or(|here| declaration(&here.1) == declaration(goals))
            if here.is_some_and(|here| declared(here.0.start) != its) {
            if let (Some(error), Some(_)) = (d.errors.first(), here) {
            if refused.iter().all(Option::is_none) {
            let (start, end) = (one(place.start, |it| it.start), one(place.end, |it| it.end));
            let checked = match self.check_with(text, edits, self.options.allow_holes) {
            let edit = Edit { span, text: new };
            let edits = self.solve((path, text), seen, offset).ok();
            let gives_up = round >= ROUNDS || checked.stopped.is_some();
            let goes = |k: usize| {
            let hole = Span::new(span.start as usize, span.end as usize);
            let its = declared(back(d.span).start);
            let mut stays = (0..written.len()).map(|k| !goes(k));
            let new = seen.written_for(&plain, hole, term, true);
            let of_a_hole = |mark: &str| {
            let one = |at: u32, within: fn(antt_ide::Span) -> u32| {
            let open = || (d.goals.iter().flat_map(|g| &g.decides)).chain(&d.obligations);
            let refused = Vec::from_iter(
            let term = self.of_a_blank_for((path, text), *hole);
            let text = (wanted && in_the_hole(text, hole).is_empty() && is_whole(&term))
            let wanted = here.as_ref().is_none_or(|it| it.0 == hole);
            let written = with_edits(text.1, edits).1;
            list => format!("{search} ({list})"),
            list if list.is_empty() => search.to_owned(),
            Ok(checked) => (checked.decls.iter())
            return Err("the text in this hole would be lost. Empty the hole first".to_owned());
            return Err(abridged(&stop.words()));
            return Err(super::NO_HOLE.to_owned());
            round += 1;
            self.accepted((path, text), (&edit, goals)).map(|_| edit)
            Some(Edit { span, text })
            Span { start, end }
            span: (*hole).into(),
            text: shown((&name, &beside), &plain, (*hole, goals), "_"),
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
        &self,
        &self,
        &self,
        &self,
        (entry.value.as_ref().filter(|it| !it.cut)).map(|it| it.glued.clone())
        (found.and_then(|it| given(&it).ok())).map_or_else(|| given(&call).or_else(solved), Ok)
        (path, text): (&str, &str),
        (path, text): (&str, &str),
        (path, text): (&str, &str),
        // (a `let` is refused as the argument of a recursive call)
        edits: &mut Vec<Edit>,
        for d in &checked.decls {
        found.blanks.dedup();
        found.blanks.sort();
        found.solved.sort();
        found.waiting.dedup();
        found.waiting.sort_by_key(|it| it.site);
        if here.as_ref().is_some_and(|it| !it.2.is_empty()) {
        if here.is_none() && seen.touches_a_hole(text, offset) {
        if let Some((hole, _)) = here.filter(is_asked)
        if let Some(new) = new(&term[at..=at + digits]) {
        if let Some(stop) = &checked.stopped {
        let (checked, written) = self.as_many((path, text), &mut edits)?;
        let (hole, goals, inside) = seen.hole_to_fill(text, offset)?;
        let (name, beside) = (free_name(seen, "it"), free_name(seen, "to_show_it"));
        let (name, beside) = (free_name(seen, "it"), free_name(seen, "to_show_it"));
        let (plain, span) = (recovery::without_comments(text), hole.into());
        let back = |place: Span| {
        let blank = |(hole, goals): &(Span, Vec<Goal>)| Edit {
        let call = match parts(&inside, " ").join(", ") {
        let column = before
        let declaration = |goals: &[Goal]| Some(goals.first()?.id.rsplit_once("/?")?.0.to_owned());
        let declared = |at: u32| checked.decls.iter().rposition(|d| back(d.span).start <= at);
        let digits = term[at + 1..]
        let edit = Edit { span, text: new };
        let entry = g.context.iter().rfind(|it| it.name == name)?;
        let fills = |(span, term): (antt_ide::Span, String)| {
        let found = found.filter(|it| is_whole(it));
        let found = match self.accepted((path, text), (&edit, &[])) {
        let given = |term: &str| {
        let here = here.transpose()?;
        let here = seen
        let here = seen.hole_at(offset);
        let is_asked = |(at, goals): &&(Span, Vec<Goal>)| {
        let is_hidden = ([hole.start, text.len() as u32].iter())
        let mut edits = Vec::from_iter(seen.goals.iter().filter(is_asked).map(blank));
        let mut edits = Vec::from_iter(solved.into_iter().filter_map(fills));
        let mut found = Constraints::default();
        let mut round = 0;
        let new = shown((&name, &beside), &plain, (hole, goals), &call);
        let plain = recovery::without_comments(text);
        let plain = recovery::without_comments(text);
        let search = if is_hidden { "Prim.search" } else { "search" };
        let solved = self.constraints((path, text), seen, offset)?.solved;
        let solved = |why| {
        let some = Some(edits).filter(|it| !it.is_empty());
        let tactic = ("search".to_owned(), antt_ide::TokenKind::Keyword);
        loop {
        match (&here, &edits[..]) {
        offset: u32,
        offset: u32,
        offset: u32,
        Ok(found)
        seen: &SurfaceAnalysis,
        seen: &SurfaceAnalysis,
        seen: &SurfaceAnalysis,
        some.ok_or("antt can't fill any empty hole here".to_owned())
        term[..*at]
        text = text + "\n" + &" ".repeat(column);
        text: (&str, &str),
        {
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
        };
        };
        };
        };
    (hole, goals): (Span, &[Goal]),
    (name, beside): (&str, &str),
    (outside_quotes(term).filter(|it| it.1 == '?').map(|it| it.0)).filter(begins)
    ) -> Result<(Checked, Vec<Range<u32>>), String> {
    ) -> Result<Constraints, String> {
    ) -> Result<Edit, String> {
    ) -> Result<Vec<Edit>, String> {
    // (a `do` block further on in the line is read by columns)
    /// [`Self::constraints`], and as many again at most. `Err`: why there is none, in words.
    /// Checks `text` with `edits`, and removes refused ones until the rest are accepted; returns that check and where each edit stands. In a refused declaration the edit nearest to the error goes first.
    /// each hole whose `_` is solved, whole or in part, with the term, which may not check if written there
    /// each written `_`, omitted argument or level that stays open, with the number by which this answer shows it in its declaration
    /// fills the hole. If `search` fails at an empty hole, the edit of [`Self::solve`] is tried. It mostly costs two or three checks. `Err`: why there is none, in words.
    /// It costs one check, or about seven if some are refused.
    /// the comparisons that wait, in the text's order ([`crate::report::constraint_text`] words one)
    /// The edit that fills the hole that touches `offset` with what `search` finds, over the terms in the hole: `{! a b !}` asks `search (a, b)`. If the term that it finds cannot be written there, the call itself
    /// The edits that fill the empty hole that touches `offset`, or each empty hole if none does, with what antt puts for a `_` in its place. They were accepted in one check. It costs the checks of
    /// What antt finds for the holes of the declaration whose hole touches `offset`, or of all declarations if no hole does. `seen` is this front end's analysis of `text`. A hole where the text that shows `_` is refused stays a hole; the one at `offset` is then asked about by itself.
    all + &term[end..]
    all.dedup();
    all.pop().filter(|_| all.is_empty())?
    Edit, Surface, SurfaceAnalysis, in_the_hole, recovery, refine::outside_quotes, refine::parts,
    fn as_many(
    for at in marks(term) {
    fresh(stem, &|name| taken().all(|it| it != name))
    if rest.split([' ', '(']).any(|it| it == "do") {
    let (before, after) = plain.split_at(hole.end as usize);
    let (mut all, mut end) = (String::new(), 0);
    let begins = |at: &usize| {
    let bound = seen.bound.iter().map(|it| &it.name);
    let goal = goals.first().and_then(|it| it.goal.as_ref());
    let hole = now.start + edit.text.rfind('?')? as u32;
    let is_a_type = goal.is_some_and(|it| matches!(parts(&it.glued, " ")[..], ["Type", _]));
    let mut all = Vec::from_iter(goals.iter().filter(|g| g.span.start == hole).map(value));
    let mut text = format!("(let {name} : {ty} = {term} in let {beside} : Type 0 = ? in {name})");
    let rest = after.lines().next().unwrap_or_default();
    let taken = || (bound.clone()).chain(seen.names_of_the_header.iter().map(|it| &it.0));
    let ty = if is_a_type { "Type _" } else { "_" };
    let value = |g: &Goal| {
    marks(term).next().is_none() && !outside_quotes(term).any(|it| "…‹".contains(it.1))
    plain: &str,
    pub blanks: Vec<(antt_ide::Span, String)>,
    pub fn auto(
    pub fn constraints(
    pub fn solve(
    pub solved: Vec<(antt_ide::Span, String)>,
    pub waiting: Vec<ConstraintRef>,
    term: &str,
    text
    }
    }
    }
    }
    }
    }
    };
    };
#[derive(Clone, Debug, Default, PartialEq, Eq)]
) -> String {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Fills holes. antt never solves a hole, so each query checks the text with `_` or a call of `search` in the hole's place, and mostly reads the term off a `let`.
/// A name that nothing in the text or its header has.
/// How often one edit of each refused declaration is given up, before all of its edits are.
/// Text for the place of `hole` that means `term`. The goal of the hole in it shows what `term` comes to, as the value of `name`.
/// The printed `term`, with what `new` gives for each `?N`.
/// The value of `name` at the hole in the text of `edit`, which stands at `now`. `None` also if it is cut, or differs between branches.
/// What antt finds with `_` in the place of holes ([`Surface::constraints`]). A hole is shown by its number, as in a goal.
/// Where the printed `term` has a `?` that begins a word, which no name does.
/// Whether the printed `term` shows no hole, nothing undetermined and nothing left out.
const ROUNDS: usize = 5;
fn free_name(seen: &SurfaceAnalysis, stem: &str) -> String {
fn marks(term: &str) -> impl Iterator<Item = usize> {
fn shown(
fn value(goals: &[Goal], name: &str, (edit, now): (&Edit, &Range<u32>)) -> Option<String> {
fn with_marks_as(term: &str, new: &dyn Fn(&str) -> Option<String>) -> String {
impl Surface {
pub struct Constraints {
pub(crate) fn is_whole(term: &str) -> bool {
use crate::report::{ConstraintRef, Goal, abridged};
use crate::session::Checked;
use crate::span::Span;
use std::ops::Range;
use super::split::{fresh, left_open, refused_at, with_edits};
use super::{
}
}
}
}
}
}
}
}
};
