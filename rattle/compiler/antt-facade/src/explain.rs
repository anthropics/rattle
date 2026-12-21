










            "possible counterexample: {}",
            Vec::from_iter(values).join(", ")
        "`omega` can't prove `{name}`: {}",
        "to prove it by hand, fill the field `{}`",
        ));
        .iter()
        .map(|it| format!("{} = {}", show(message, &it.atom), it.value));
        _ => &[],
        _ => None,
        Added::LongTermsAreShownComputed { terms, .. }
        fields.join(".")
        lines.push(format!(
        lines.push(format!("the term in it doesn't fit: {error}"));
        lines.push(format!("the term in it may fit; {rest}"));
        return None;
        show(message, &goal.shown)
        WayStep::Field { name } => Some(name.spelled()),
        | Added::WhatShortTermsComputeTo { terms, .. } => terms.as_slice(),
    ));
    )];
    antt_syntax::part(&computed.map_or(term, |pair| &pair.computed).part()).into_owned()
    failed_field(&error.message).unwrap_or_else(|| error.lines(0).join("\n"))
    if !fails_at.is_empty() {
    if let Some(error) = goal.probe_error() {
    let computed = pairs.find(|pair| pair.stated == *term);
    let fields = Vec::from_iter(goal.way.iter().filter_map(|step| match step {
    let finding = message.matter()?.by_a_tactic()?.as_a()?;
    let Finding::GoalDoesNotFollow { fails_at, read, .. } = finding else {
    let goal = read.part.as_ref()?;
    let mut lines = vec![format!(
    let mut lines = vec![format!("this hole needs `{ty}`")];
    let mut pairs = message.added().iter().flat_map(|added| match added {
    let name = fields.iter().rfind(|name| name.parse::<usize>().is_err())?;
    let ty = goal.computed.clone().unwrap_or_else(|| goal.goal_text());
    let values = fails_at
    lines.join("\n")
    lines.push(format!(
    lines.push(goal.context_text());
    Some(lines.join("\n"))
    }
    }
    } else if let Some(rest) = goal.probe.as_ref().and_then(|it| it.unchecked.as_ref()) {
    }));
    });
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The words of an error.
/// For a probe, `{! term !}`, it also says why the term doesn't fit.
/// Says which field of a goal `omega` failed on, more briefly than antt does.
/// Shows what `term` computes to, if the message has that.
fn failed_field(message: &Message) -> Option<String> {
fn show(message: &Message, term: &ShownTerm) -> String {
pub(crate) fn explain(error: &ElabError) -> String {
pub(crate) fn explain_hole(goal: &Goal) -> String {
use antt_elab::elab::error::ElabError;
use antt_elab::elab::forms::omega::Finding;
use antt_elab::elab::forms::omega::WayStep;
use antt_elab::matter::Added;
use antt_elab::matter::ShownTerm;
use antt_elab::message::antt_syntax;
use antt_elab::message::Message;
use antt_elab::report::Goal;
}
}
}
}
