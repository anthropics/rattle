







                        "{said} (it lacks {})",
                        by.t.el.level_legend(by.t.level_meta(k)).whose
                    "the {part} of the hypothesis `{of}`"
                    "the {part} of the listed term `{entry}`"
                    ),
                    _ => said,
                    Some(&Part::Level(k)) => format!(
                added(by, it, code, fields).map_or_else(Ok, Err)
                let of = if field(it, "of").is_some() {
                let said = filled(by, of, it);
                match field(it, "lacks") {
                }
                } else {
                };
            "`omega` does not read this entry, and went on without it",
            "`{tactic}` stands in a signature or an `abbrev`, so the term that it found is part of what others read. To choose the term yourself, write it in place of the call",
            "`{tactic}` stands in the body of an `unfoldable` definition, so the term that it found is part of what others read where they unfold it. To choose the term yourself, write one in place of the call",
            "`{who}` was called while this was not yet determined: {all}{more}. It went by what is known, and passed over what hangs on the rest. With that written out the call may find another proof: write out what is meant to serve"
            "Each call is handed its goal and the variables in its reach, and the declaration pays for that at each of its calls. Prove a part as a lemma of its own, with fewer variables in scope, or list what a call needs after `only`",
            "if `n + 1` is to meet `suc n`: a native operation computes only at literals, so list the law `add-one : n + 1 ≡ suc n` of `native.Numerals` first"
            "the goal is well typed only because any two proofs of `⊥` or of a negation are equal (also in the law fields of a record), which `{tactic}` does not use: state it with one such proof where it has two",
            "what this call of `{tactic}` sees",
            (out, rest) = (format!("{out}{before}{{{braced}}}"), after);
            .unwrap_or_else(|it| it);
            _ => (Plain, code),
            _ => String::new(),
            break;
            continue;
            format!(" and {} more", open.len() - 4)
            IdleEntry,
            let others = [super::rewriting::added, super::of_omega::added];
            None if name == "tactic" => out += &by.tactic,
            None if name.contains(' ') => out += &format!("{{{name}}}"),
            part => out += &by.said(part.map_or(&Part::Absent, |it| &it.1)),
            Part::Row(it) => {
            Plain,
            ReadByOthers,
            ReadByOthers,
            return (others.into_iter().try_fold(refusal, |it, added| {
            Some(Part::Word(_)) => (IdleEntry, code),
            Some(Part::Word(kind)) if kind == "read-by-others" => (ReadByOthers, code),
            String::new()
            }
            }))
        "cc-went" => by.went(fields),
        "goes-by-spelling" => (
        "handing" => Some([
        "idle-entry" => (IdleEntry, "`{tactic}` made no use of {entries}"),
        "in-words" => Some(["{what}", "{about}"].map(|it| filled(by, it, fields))),
        "omega-does-not-read-this-entry" => (
        "omega-solving" => super::of_omega::doing(by, fields),
        "one-more" => {
        "rw" => super::rewriting::account(by, fields),
        "rw" | "rw-reading" => Some(super::rewriting::doing(by, code, fields)),
        "simp" => super::simp::account(by, fields),
        "simp-rounds" | "reify-reading-off-values" => super::simp::doing(by, code, fields),
        "stands-where-others-may-unfold" => (
        "stands-where-others-read" => (
        ),
        ),
        ),
        ),
        );
        ].map(|it| filled(by, it, fields))),
        _ => filled(by, code, fields),
        _ => match field(fields, "@kind") {
        _ => super::search::doing(by, code, fields),
        _ => {
        _ if let Some(both) = super::grind_cc::doing(code) => Some(both.map(String::from)),
        _ if let Some(it) = super::grind_cc::advice(code) => it,
        Err(refusal) => refusal,
        format!("deciding {what}"),
        if let Some((braced, after)) = after.strip_prefix('{').and_then(|it| it.split_once("}}")) {
        let (code, fields) = crate::matter::form_of(field(fields, "doing")?)?;
        let [_, about] = doing(by, code, fields)?;
        let all = Vec::from_iter(open.iter().take(4).map(one)).join(", ");
        let more = if open.len() > 4 {
        let one = |it: &Part| match it {
        let said = format!(
        let Some((name, after)) = after.split_once('}') else {
        let who = by.tactic.clone();
        match fields.iter().find(|it| it.0 == name) {
        Ok(added) => return added,
        out += before;
        Outstanding::WhatATacticWasDeciding,
        rest = after;
        return by.note(kind, said);
        return by.note(Plain, said);
        return refusal.advise_perhaps(advice);
        return said;
        return Some((Outstanding::WhatATacticWasDeciding, about));
        return;
        return;
        Tactic as Plain, TacticIdleEntry as IdleEntry, TacticReadByOthers as ReadByOthers,
        }
        }
        }
        }
        } else {
        },
        };
        };
        };
    ))
    by.note(kind, text);
    by.t.st.m.meter.probe();
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    code: &str,
    code: &str,
    fields: &Fields,
    fields: &Fields,
    fields: &Fields,
    if by.note_of_grind_or_cc(code, fields) || super::simp::note(by, code, fields) {
    if code == "about" {
    if let ("went-by-what-is-known", Some(Part::List(open))) = (code, field(fields, "open")) {
    if let said @ Some(_) = super::rewriting::not_yet(by, code, fields) {
    if let Some((kind, said)) = super::rewriting::note(by, code, fields) {
    if let Some(advice) = super::search::advice(by, code, fields) {
    if super::search::note(by, code, fields) {
    let (kind, text) = match code {
    let (mut out, mut rest) = (String::new(), text);
    let [what, _] = doing(by, code, fields)?;
    let advice = match code {
    let refusal = match super::simp::added(by, refusal, code, fields) {
    let text = filled(by, text, fields);
    match code {
    match code {
    out + rest
    refusal.advise_perhaps(filled(by, advice, fields))
    refusal: ElabError,
    Some((
    use NoteKind::{
    while let Some((before, after)) = rest.split_once('{') {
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
    };
    };
    };
    };
) -> ElabError {
) -> Option<(Outstanding, String)> {
) -> Option<[String; 2]> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The sentences of tactics' notes, and of what they add to a refusal, by their codes.
/// `text` with the field of that name for each `{name}`; `{tactic}` is the call's, if there is no such field.
/// A field that is a sentence.
/// The refusal with what the field `@more` adds.
/// What a call is deciding (the words after "it stopped while deciding"), and what that costs and the ways round it.
/// What an editor shows at the tactic's name.
pub(super) fn account(by: &mut Maker<'_, '_, '_, '_, '_>, code: &str, fields: &Fields) -> String {
pub(super) fn added(
pub(super) fn doing(
pub(super) fn filled(by: &mut Maker<'_, '_, '_, '_, '_>, text: &str, fields: &Fields) -> String {
pub(super) fn not_yet(
pub(super) fn note(by: &mut Maker<'_, '_, '_, '_, '_>, code: &str, fields: &Fields) {
use crate::elab::shows::ElabError;
use crate::matter::{Outstanding, Part};
use crate::report::NoteKind;
use super::{Fields, Maker, field};
}
}
}
}
}
}
