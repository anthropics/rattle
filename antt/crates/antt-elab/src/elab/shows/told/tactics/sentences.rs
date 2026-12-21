// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sentences of tactics' notes, and of what they add to a refusal, by their codes.

use super::{Fields, Maker, field};
use crate::elab::shows::ElabError;
use crate::matter::{Outstanding, Part};
use crate::report::NoteKind;

/// `text` with the field of that name for each `{name}`; `{tactic}` is the call's, if there is no such field.
pub(super) fn filled(by: &mut Maker<'_, '_, '_, '_, '_>, text: &str, fields: &Fields) -> String {
    let (mut out, mut rest) = (String::new(), text);
    while let Some((before, after)) = rest.split_once('{') {
        if let Some((braced, after)) = after.strip_prefix('{').and_then(|it| it.split_once("}}")) {
            (out, rest) = (format!("{out}{before}{{{braced}}}"), after);
            continue;
        }
        let Some((name, after)) = after.split_once('}') else {
            break;
        };
        out += before;
        match fields.iter().find(|it| it.0 == name) {
            None if name == "tactic" => out += &by.tactic,
            None if name.contains(' ') => out += &format!("{{{name}}}"),
            part => out += &by.said(part.map_or(&Part::Absent, |it| &it.1)),
        }
        rest = after;
    }
    out + rest
}

pub(super) fn note(by: &mut Maker<'_, '_, '_, '_, '_>, code: &str, fields: &Fields) {
    use NoteKind::{
        Tactic as Plain, TacticIdleEntry as IdleEntry, TacticReadByOthers as ReadByOthers,
    };
    if by.note_of_grind_or_cc(code, fields) || super::simp::note(by, code, fields) {
        return;
    }
    if let ("went-by-what-is-known", Some(Part::List(open))) = (code, field(fields, "open")) {
        let one = |it: &Part| match it {
            Part::Row(it) => {
                let of = if field(it, "of").is_some() {
                    "the {part} of the hypothesis `{of}`"
                } else {
                    "the {part} of the listed term `{entry}`"
                };
                let said = filled(by, of, it);
                match field(it, "lacks") {
                    Some(&Part::Level(k)) => format!(
                        "{said} (it lacks {})",
                        by.t.el.level_legend(by.t.level_meta(k)).whose
                    ),
                    _ => said,
                }
            }
            _ => String::new(),
        };
        let all = Vec::from_iter(open.iter().take(4).map(one)).join(", ");
        let more = if open.len() > 4 {
            format!(" and {} more", open.len() - 4)
        } else {
            String::new()
        };
        let who = by.tactic.clone();
        let said = format!(
            "`{who}` was called while this was not yet determined: {all}{more}. It went by what is known, and passed over what hangs on the rest. With that written out the call may find another proof: write out what is meant to serve"
        );
        return by.note(Plain, said);
    }
    if let Some((kind, said)) = super::rewriting::note(by, code, fields) {
        return by.note(kind, said);
    }
    if super::search::note(by, code, fields) {
        return;
    }
    let (kind, text) = match code {
        "goes-by-spelling" => (
            Plain,
            "the goal is well typed only because any two proofs of `⊥` or of a negation are equal (also in the law fields of a record), which `{tactic}` does not use: state it with one such proof where it has two",
        ),
        "stands-where-others-read" => (
            ReadByOthers,
            "`{tactic}` stands in a signature or an `abbrev`, so the term that it found is part of what others read. To choose the term yourself, write it in place of the call",
        ),
        "stands-where-others-may-unfold" => (
            ReadByOthers,
            "`{tactic}` stands in the body of an `unfoldable` definition, so the term that it found is part of what others read where they unfold it. To choose the term yourself, write one in place of the call",
        ),
        "omega-does-not-read-this-entry" => (
            IdleEntry,
            "`omega` does not read this entry, and went on without it",
        ),
