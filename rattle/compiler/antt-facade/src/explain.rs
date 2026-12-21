// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of an error.

use antt_elab::elab::error::ElabError;
use antt_elab::elab::forms::omega::Finding;
use antt_elab::elab::forms::omega::WayStep;
use antt_elab::matter::Added;
use antt_elab::matter::ShownTerm;
use antt_elab::message::Message;
use antt_elab::message::antt_syntax;
use antt_elab::report::Goal;

pub(crate) fn explain(error: &ElabError) -> String {
    failed_field(&error.message).unwrap_or_else(|| error.lines(0).join("\n"))
}

/// For a probe, `{! term !}`, it also says why the term doesn't fit.
pub(crate) fn explain_hole(goal: &Goal) -> String {
    let ty = goal.computed.clone().unwrap_or_else(|| goal.goal_text());
    let mut lines = vec![format!("this hole needs `{ty}`")];

    if let Some(error) = goal.probe_error() {
        lines.push(format!("the term in it doesn't fit: {error}"));
    } else if let Some(rest) = goal.probe.as_ref().and_then(|it| it.unchecked.as_ref()) {
        lines.push(format!("the term in it may fit; {rest}"));
    }
    lines.push(goal.context_text());
    lines.join("\n")
}

/// Says which field of a goal `omega` failed on, more briefly than antt does.
fn failed_field(message: &Message) -> Option<String> {
    let finding = message.matter()?.by_a_tactic()?.as_a()?;
    let Finding::GoalDoesNotFollow { fails_at, read, .. } = finding else {
        return None;
    };
    let goal = read.part.as_ref()?;
