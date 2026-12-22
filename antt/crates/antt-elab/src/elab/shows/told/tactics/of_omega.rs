




                    &cx,
                    &quoted.print(),
                    (goal, t),
                    .filter_map(|it| Some(by.term(it)?.part()))
                    .iter()
                    .min_by_key(|it| it.print().len()),
                    by.at,
                    by.t.st,
                (by.t.el).look_later_for_what_it_is_stuck_on(
                (field(fields, "goal").and_then(|it| by.placed(it)), quoted)
                );
                _ => None,
                let goal = cx.k.eval(by.t.st, t);
                Some(Part::List(all)) => all
            "",
            "",
            "",
            "",
            "`lemma {1}`",
            "`lemma {1}`",
            "`omega` finds an entry's levels only where it finds its arguments, and this type is shown with them at 0. If it has one of those forms, write the levels that the goal needs, as in ",
            "`omega` takes `{atom}` for an unknown number, and does not try each value of `{on}`: call `grind` with the same list, which does",
            "`omega` then went on past its bounds, and gave up: for that it has {steps} steps in a call",
            "`{entry}` was not used: nothing that fits it shows its levels. If it is needed, write them, as in ",
            "if `{equation}` is needed, list by its name a lemma from such an equation to `≤`, `<`, `≡` or `≢` between numbers: `omega` does not read the equation, and takes such a lemma as a rule",
            "if a function in `{field}` proves it, list that function: `omega` did not enter that record",
            .any(|it| matches!(it, WayStep::Under { binder } if binder.spelled() == p))
            by.printed = printed;
            if let (Some((cx, t)), Some(quoted)) =
            let printed = std::mem::take(&mut by.printed);
            let quoted = match field(fields, "quoted") {
            matches!(step, WayStep::Under { .. }),
            return Ok(refusal);
            WayStep::Field { name } => (if under { ")." } else { "." }, name),
            WayStep::Under { binder } => (if written.is_empty() { "" } else { " " }, binder),
            written + joint + name.spelled(),
            {
            }
            };
        "`omega` brings the type of each hypothesis in reach to its head form, and compares the terms that it does not look into with one another. Ways round: list the hypotheses that the call needs after `only`, `omega only h`, or prove the fact as a lemma of its own, with fewer hypotheses in reach".into(),
        "omega-chooses-by-a-term" => (
        "omega-did-not-enter" => (
        "omega-found-no-levels" => (
        "omega-gave-up-past-its-bounds" => (
        "omega-reads-no-flag" => (
        "omega-write-the-levels" => (
        "searched-in-vain" => {
        "the goal".into()
        (written, under) = (
        ),
        ),
        ),
        ),
        ),
        ),
        );
        .cloned()
        .collect()
        .count();
        .filter(|it| it.0 != "computes_to" || shown != computed)
        .filter(|it| matches!(it, [WayStep::Under { .. }, WayStep::Field { .. }]))
        .find(|p| !taken(p))
        .into_iter()
        .iter()
        .unwrap_or("p");
        .windows(2)
        _ => return Err(refusal),
        format!("the part `{written}` of the goal")
        format!("whether {what} follows from the hypotheses by linear arithmetic (`omega`)"),
        let (joint, name) = match step {
        Some(crate::message::antt_syntax::part(&by.term(field(fields, it)?)?.part()).into_owned())
        way.iter()
        written = "(".repeat(closes) + proof;
        }
        };
    ])
    by.printed = printed;
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    fields
    fields: &Fields,
    fields: &Fields,
    for step in &way {
    if closes > 0 {
    let (advice, end) = match code {
    let (mut written, mut under) = (String::new(), false);
    let [shown, computed] = ["shown", "computes_to"].map(|it| {
    let closes = way
    let printed = std::mem::take(&mut by.printed);
    let proof = ["p", "q", "r", "s"]
    let taken = |p: &str| {
    let way: Vec<WayStep> = crate::matter::Datum::of_part(field(fields, "way")?, by)?;
    let what = if way.is_empty() {
    Ok(refusal.advise_perhaps(filled(by, advice, fields) + end))
    refusal: ElabError,
    Some([
    }
    }
    } else {
    });
    };
    };
    };
) -> Result<ElabError, ElabError> {
) -> Vec<(String, Part)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The sentences of `omega`.
/// What a part computes to is told only if it reads otherwise.
pub(super) fn added(
pub(super) fn as_it_reads(
pub(super) fn doing(by: &mut Maker<'_, '_, '_, '_, '_>, fields: &Fields) -> Option<[String; 2]> {
use crate::elab::shows::ElabError;
use crate::elab::shows::forms::omega::WayStep;
use crate::matter::Part;
use super::sentences::filled;
use super::{Fields, Maker, field};
}
}
}
