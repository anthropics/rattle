// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One step at a hole: the term in it replaces the hole, applied to holes if need be; an empty hole gets the form that its type asks for.

use super::{Edit, Surface, SurfaceAnalysis, recovery};
use crate::span::Span;
use antt_ide::Analysis;

/// How many arguments are tried, at most, beyond those that the term's type shows.
const HIDDEN: usize = 3;
/// And how many in all, beside the likely number.
const MOST: usize = 8;

const NO_STEP: &str = "antt has no first step for this goal. Write a constructor or a function in the hole, as in `{! f !}`";

impl Surface {
    /// The edit that takes one step at the hole that touches `offset`. `{! e !}` becomes `e` if that fits, else `e` applied to as many holes as fit. An empty hole
    /// at a function or path type becomes a `λ`, at a product a tuple of holes, and at a record type a record of holes. `seen` is this front end's analysis of `text`. Each try costs a check of the edited text; mostly
    /// there are one or two, and up to ten before a refusal. `Err`: why there is none, in words.
    pub fn refine(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Edit, String> {
        let (hole, goals) = seen.written_hole_at(offset)?;
        if seen.is_in_a_probe(*hole) {
            return Err(super::IN_A_PROBE.to_owned());
        }
        let (from, to) = (hole.start as usize, hole.end as usize);
        let term = super::in_the_hole(text, *hole);
        let plain = recovery::without_comments(text);
        if text[from..to] != plain[from..to] {
            return Err(super::A_COMMENT.to_owned());
        }
        // (a `do` block is read by columns: if its first statement is on the first of several lines, it keeps its column)
        let first = term.split_once('\n').map_or("", |it| it.0.trim_end());
        let before = match first.rsplit(['(', ' ']).skip(1).any(|it| it == "do") {
            true => text[from..term.as_ptr() as usize - text.as_ptr() as usize].replace("{!", "  "),
            false => String::new(),
        };
        let opens = term.len() - term.trim_start_matches('(').len();
        let lacks = std::cell::RefCell::new(Vec::new());
        let tried = |term: &str| {
            let new = seen.written_for(&plain, *hole, term, before.is_empty());
            let (added, rest) = new.split_at(new.len() - new.trim_start_matches('(').len() - opens);
            let before = before.get(added.len()..).unwrap_or_default();
            let edit = Edit {
                span: (*hole).into(),
                text: format!("{added}{before}{rest}"),
            };
            let checked = self.check((path, text), &edit)?;
            let Some(refusal) = edit.refused(&checked) else {
                let open = super::split::left_open(&edit.written(), goals, &checked);
                return open.map_or(Ok(edit), Err);
            };
            lacks.replace(fields_lacking(refusal));
            Err(crate::report::abridged(&refusal.words()))
        };
        let goal = (goals.first())
            .and_then(|g| g.computed.clone().or(Some(g.goal.as_ref()?.glued.clone())));
        let goal = goal.unwrap_or_default();
        if term.is_empty() {
            let taken = seen.names_at(hole.start);
            let taken = |name: &str| taken.iter().any(|it| it.0 == name);
            if let Some(form) = introduction(&goal, &taken) {
                // (the goal shows implicit arguments as explicit ones and a λ skips them: if refused, bind the first alone)
                let first = (form.strip_prefix("λ ")).and_then(|it| Some(it.split_once(' ')?.0));
                let shorter = first.filter(|it| !it.ends_with('.'));
                let shorter = || tried(&format!("λ {}. ?", shorter?)).ok();
                return tried(&form).or_else(|why| shorter().ok_or(why));
            }
            // (`record {}` is a type too)
            if !goal.starts_with("Type ")
                && let Ok(edit) = tried("record {}")
            {
                return Ok(edit);
            }
            let fields = lacks.take();
            if !fields.is_empty() {
                let each = fields.iter().map(|field| format!("{field} = ?"));
                return tried(&format!("record {{ {} }}", Vec::from_iter(each).join("; ")));
            }
            // (a path is a function of a dimension)
            let line = format!("λ {}. ?", super::split::fresh("i", &|it| !taken(it)));
            return tried(&line).map_err(|_| NO_STEP.to_owned());
        }
        if (goals.iter().filter_map(|g| g.probe.as_ref())).all(|it| it.fits) {
            return tried(term);
        }
        let at = term.as_ptr() as usize - text.as_ptr() as usize;
        let hover = seen.type_of(antt_ide::Span::new(at, at + term.len()));
        let its = hover.map(|it| match it.instantiated {
            Some(ty) => ty,
            None => {
                (it.declared.split_once(" : ")).map_or(it.declared.clone(), |it| it.1.to_owned())
            }
        });
        let shown = binders(&its.unwrap_or_default()).len();
        let likely = shown.saturating_sub(binders(&goal).len()).max(1);
        let words = parts(term, " ");
        let is_of_an_operator = |word: &&str| {
            let its = seen.hover((word.as_ptr() as usize - text.as_ptr() as usize) as u32);
            let named = |it: &antt_ide::Hover| Some(it.declared.split_once(" : ")?.0.contains('◌'));
            !word.contains(['◌', '(']) && its.as_ref().and_then(named) == Some(true)
        };
        let runs_on = words.iter().any(|it| ["λ", "let", "do"].contains(it));
        // (`f ∘ g ?` would apply `g` alone, which is tried last)
        let whole = runs_on || words.iter().any(is_of_an_operator);
        let applied = |k: usize| match whole {
            true => format!("({term}){}", " ?".repeat(k)),
            false => format!("{term}{}", " ?".repeat(k)),
        };
        let others = (1..=(shown + HIDDEN).min(MOST)).filter(|k| *k != likely);
