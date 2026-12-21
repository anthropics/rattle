// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sentences of `omega`.

use super::sentences::filled;
use super::{Fields, Maker, field};
use crate::elab::shows::ElabError;
use crate::elab::shows::forms::omega::WayStep;
use crate::matter::Part;

pub(super) fn added(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    refusal: ElabError,
    code: &str,
    fields: &Fields,
) -> Result<ElabError, ElabError> {
    let (advice, end) = match code {
        "omega-gave-up-past-its-bounds" => (
            "`omega` then went on past its bounds, and gave up: for that it has {steps} steps in a call",
            "",
        ),
        "omega-write-the-levels" => (
            "`omega` finds an entry's levels only where it finds its arguments, and this type is shown with them at 0. If it has one of those forms, write the levels that the goal needs, as in ",
            "`lemma {1}`",
        ),
        "omega-did-not-enter" => (
            "if a function in `{field}` proves it, list that function: `omega` did not enter that record",
            "",
        ),
        "omega-reads-no-flag" => (
            "if `{equation}` is needed, list by its name a lemma from such an equation to `≤`, `<`, `≡` or `≢` between numbers: `omega` does not read the equation, and takes such a lemma as a rule",
            "",
        ),
        "omega-found-no-levels" => (
            "`{entry}` was not used: nothing that fits it shows its levels. If it is needed, write them, as in ",
            "`lemma {1}`",
        ),
        "omega-chooses-by-a-term" => (
            "`omega` takes `{atom}` for an unknown number, and does not try each value of `{on}`: call `grind` with the same list, which does",
            "",
        ),
        "searched-in-vain" => {
            let printed = std::mem::take(&mut by.printed);
            let quoted = match field(fields, "quoted") {
                Some(Part::List(all)) => all
                    .iter()
                    .filter_map(|it| Some(by.term(it)?.part()))
                    .min_by_key(|it| it.print().len()),
                _ => None,
            };
            by.printed = printed;
            if let (Some((cx, t)), Some(quoted)) =
                (field(fields, "goal").and_then(|it| by.placed(it)), quoted)
            {
                let goal = cx.k.eval(by.t.st, t);
                (by.t.el).look_later_for_what_it_is_stuck_on(
                    &cx,
                    by.t.st,
                    by.at,
                    &quoted.print(),
                    (goal, t),
                );
