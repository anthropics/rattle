













                    .not_yet(&question.doing)
                    .words(" — it stopped while ")
                    .words("; about that question: "),
                ": this declaration has 32,768 level parameters or more, and antt takes fewer",
                .filter(|spent| spent.phase == phase)
                .map(|spent| spent.steps)
                .sum()
                0 => "% went to ",
                _ => "% to ",
                false => to
                Phase::Clauses => "compiling the clauses",
                Phase::Confirmation => "confirming the compiled clauses",
                Phase::Signature => "the signature",
                Phase::Terms => "elaborating terms",
                Phase::Unification => "comparisons (unification)",
                Phase::Zonking => "putting solutions in place (zonking)",
                to.words(", ");
                to.words("; it stopped while ").not_yet(&question.doing);
                true => to.words(" — about that question: "),
            (false, false) => "in its elaboration",
            (false, true) => "in its elaboration (",
            (self.phases.iter())
            (true, _) => AFTER_THE_KERNEL_STOPPED,
            );
            0 => {}
            == (Limit::Ids, antt_values::level::MOST_PARAMETERS.into())
            _ => drop(to.words(", ")),
            _ if k + 1 == items.len() => drop(to.words(" and ")),
            at.word(to.words("it was elaborating the text at "));
            false => " — of its ",
            if let Some(question) = &self.deciding {
            if nth > 0 {
            match more {
            return;
            return;
            to.not_yet(&question.about);
            to.not_yet(compared);
            to.number(spent.steps * 100 / steps).words(match nth {
            to.words(
            to.words(")");
            to.words(": ");
            to.words(": the cost is in comparing two terms or types, which is where a computation that blows up shows");
            to.words(": what antt filled in is long to write out. Where a chain's terms grow link by link, state a part of it as a lemma of its own");
            to.words("–").place(end);
            to.words(match spent.phase {
            to.words(TOIL_OF_A_LONG_CONTEXT);
            to.words(WORK_ON_THE_CLAUSES);
            true => " — of that elaboration's ",
            }
            }
            });
            });
            };
        // (`met` has this task's own count, unless the task was given a part of the limit: then it has the whole limit, which the kernel's check met)
        // (no colon before the list: a summary is cut back to the last clause that fits, and would end in the colon)
        // (of what the elaborator meters as toil, one thing is not on the list of the limit's own sentence: a context's entries)
        // (what the task was deciding is named beside the place and explained at the end; with no place kept, both at the end)
        for (nth, spent) in shares.into_iter().enumerate() {
        if (met.limit(), met.figures().limit)
        if after_the_kernel && more {
        if after_the_kernel || more {
        if let Some(at) = &self.at {
        if let Some(compared) = &self.compared {
        if let Some(end) = self.to {
        if let Some(question) = &self.deciding {
        if met.limit() == Limit::Toil {
        if most(of(Phase::Clauses) + of(Phase::Confirmation)) {
        if self.phases.is_empty() {
        let after_the_kernel = self.steps < met.figures().steps;
        let more = self.at.is_some();
        let most = |spent: u64| spent * 10 >= steps * 9;
        let mut shares: Vec<&SpentOn> = self.phases.iter().collect();
        let of = |phase: Phase| -> u64 {
        let steps = self.steps;
        match k {
        one(to, item);
        self.where_the_steps_went(to, after_the_kernel);
        shares.retain(|spent| spent.steps * 100 >= steps);
        shares.sort_by_key(|spent| std::cmp::Reverse(spent.steps));
        to.number(steps).words(" steps, ");
        to.place(self.from);
        to.words(" (antt's JSON report has the figures, under `steps.phases`)");
        to.words(": ").limit_met(met);
        to.words(match (after_the_kernel, more) {
        to.words(match after_the_kernel {
        {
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
        }
        }
        } else if most(of(Phase::Unification)) {
        } else if most(of(Phase::Zonking)) {
        });
        });
        };
    "in the kernel's check of it (a second elaboration, cut short, found no fault";
    /// do not add up to its steps. (The report's `steps.phases` adds up all the declaration's tasks, so it can hold more.)
    /// Each kind of work that took 1 % or more of the steps (shares are rounded down), the largest first, and what follows where one kind took nine tenths.
    /// every run of the unifier, with the solving that it sets off
    /// putting solutions in the places of solved metavariables
    /// terms, and whatever no other kind claims
    /// the check that the written clauses hold of what they were compiled to
    /// the clause compiler
    /// the comparison that it stopped in: its two types, and two calls that it had gone on to compute; before it, what the kernel's check had unfolded that holds a recursion
    /// the kind of work
    /// the question, as it stands after "it stopped while"
    /// the signature
    /// the steps of the task that stopped, by what they were spent on: all six kinds, in the order signature, terms, unification, clauses, confirmation, zonking; empty: the task kept none, or they
    /// the steps that the task had taken; fewer than the finding's `met` names, if the kernel's check met the step limit and this task is a second elaboration, cut short
    /// the steps that went into it
    /// the text that was being elaborated; none: no place was kept
    /// The whole sentence of a declaration whose elaboration met `met`, or whose check by the kernel did.
    /// what is told about that question
    /// what the task was deciding
    /// where it begins; the place has the whole range
    /// where it ends, one past its last character; none: a host's ticket, which is one place
    Clauses,
    Confirmation,
    fn where_the_steps_went(&self, to: &mut Wording, after_the_kernel: bool) {
    for (k, item) in items.iter().enumerate() {
    pub about: NotYet,
    pub at: Option<Stretch>,
    pub compared: Option<NotYet>,
    pub deciding: Option<Question>,
    pub doing: NotYet,
    pub from: Place,
    pub phase: Phase,
    pub phases: Vec<SpentOn>,
    pub steps: u64,
    pub steps: u64,
    pub to: Option<Place>,
    pub(super) fn word(&self, to: &mut Wording) {
    pub(super) fn word(&self, to: &mut Wording, met: LimitMet) {
    Signature,
    Terms,
    Unification,
    Zonking,
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a refusal at a limit tells of the task that met it: where it stood, and where its steps had gone. The finding is `kernel_rejected`'s.
/// "a", "a and b", "a, b and c".
/// A stretch of the text, as antt writes one: `3:1–3:20`.
/// So many of a task's steps went into one kind of work.
/// What a task was deciding when it stopped.
/// What an elaboration's steps are spent on (`elab::Phase`).
/// Where a declaration's elaboration stood when a limit stopped it, and where its steps had gone.
const AFTER_THE_KERNEL_STOPPED: &str =
const TOIL_OF_A_LONG_CONTEXT: &str = " — in an elaboration, this count also includes the entries of a long context: all of them, `let`s included, are gone over for each thing that antt leaves to be filled in beneath them (a `_`, an omitted implicit argument, a hole), for each `where` function, and in some rarer places";
const WORK_ON_THE_CLAUSES: &str = ": that is work on this declaration's clauses: a match that is genuinely large, or a computation in an index of a type it matches on";
impl Stretch {
impl WhereATaskStopped {
pub enum Phase {
pub struct Question {
pub struct SpentOn {
pub struct Stretch {
pub struct WhereATaskStopped {
pub(super) fn listed<T>(to: &mut Wording, items: &[T], one: impl Fn(&mut Wording, &T)) {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
use crate::elab::error::{Limit, LimitMet};
use crate::message::Place;
use super::{NotYet, Wording};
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
}
}
}
