// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a refusal at a limit tells of the task that met it: where it stood, and where its steps had gone. The finding is `kernel_rejected`'s.

use super::{NotYet, Wording};
use crate::elab::error::{Limit, LimitMet};
use crate::message::Place;

const TOIL_OF_A_LONG_CONTEXT: &str = " — in an elaboration, this count also includes the entries of a long context: all of them, `let`s included, are gone over for each thing that antt leaves to be filled in beneath them (a `_`, an omitted implicit argument, a hole), for each `where` function, and in some rarer places";

const WORK_ON_THE_CLAUSES: &str = ": that is work on this declaration's clauses: a match that is genuinely large, or a computation in an index of a type it matches on";

const AFTER_THE_KERNEL_STOPPED: &str =
    "in the kernel's check of it (a second elaboration, cut short, found no fault";

shaped! {
/// Where a declaration's elaboration stood when a limit stopped it, and where its steps had gone.
pub struct WhereATaskStopped {
    /// the steps that the task had taken; fewer than the finding's `met` names, if the kernel's check met the step limit and this task is a second elaboration, cut short
    pub steps: u64,
    /// the text that was being elaborated; none: no place was kept
    pub at: Option<Stretch>,
    /// what the task was deciding
    pub deciding: Option<Question>,
    /// the steps of the task that stopped, by what they were spent on: all six kinds, in the order signature, terms, unification, clauses, confirmation, zonking; empty: the task kept none, or they
    /// do not add up to its steps. (The report's `steps.phases` adds up all the declaration's tasks, so it can hold more.)
    pub phases: Vec<SpentOn>,
    /// the comparison that it stopped in: its two types, and two calls that it had gone on to compute; before it, what the kernel's check had unfolded that holds a recursion
    pub compared: Option<NotYet>,
}
}

shaped! {
/// A stretch of the text, as antt writes one: `3:1–3:20`.
pub struct Stretch {
    /// where it begins; the place has the whole range
    pub from: Place,
    /// where it ends, one past its last character; none: a host's ticket, which is one place
    pub to: Option<Place>,
}
}

impl Stretch {
    pub(super) fn word(&self, to: &mut Wording) {
        to.place(self.from);
        if let Some(end) = self.to {
            to.words("–").place(end);
        }
    }
}

/// "a", "a and b", "a, b and c".
pub(super) fn listed<T>(to: &mut Wording, items: &[T], one: impl Fn(&mut Wording, &T)) {
    for (k, item) in items.iter().enumerate() {
        match k {
            0 => {}
            _ if k + 1 == items.len() => drop(to.words(" and ")),
            _ => drop(to.words(", ")),
        }
        one(to, item);
    }
}

shaped! {
/// What a task was deciding when it stopped.
pub struct Question {
    /// the question, as it stands after "it stopped while"
    pub doing: NotYet,
    /// what is told about that question
    pub about: NotYet,
}
}

shaped! {
/// So many of a task's steps went into one kind of work.
pub struct SpentOn {
    /// the kind of work
    pub phase: Phase,
    /// the steps that went into it
    pub steps: u64,
}
}

shaped! {
/// What an elaboration's steps are spent on (`elab::Phase`).
pub enum Phase {
    /// the signature
    Signature,
    /// terms, and whatever no other kind claims
    Terms,
    /// every run of the unifier, with the solving that it sets off
    Unification,
    /// the clause compiler
    Clauses,
    /// the check that the written clauses hold of what they were compiled to
    Confirmation,
    /// putting solutions in the places of solved metavariables
    Zonking,
}
}

