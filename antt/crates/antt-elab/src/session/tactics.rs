// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tactics that the core is given.

use super::*;
use crate::tactic::{Runs, STEPS};
use antt_tree::call::{Answer, Around, Form, Reads, Said, Shape, Tactic, Tactics, Takes, Task};
use antt_tree::looks::Looks;
use antt_tree::syntax::{CallId, Tm, TmId};
use antt_tree::{Item, Tree};
use std::cell::RefCell;

/// The prelude's tactics that may make a last attempt.
const TRY_AGAIN: [&str; 7] = ["rw", "rw⁻¹", "simp", "search", "grw", "cc", "omega"];

pub(super) struct Calls<'h> {
    /// with whether it is one of [`TRY_AGAIN`]
    rows: Vec<(
        Item,
        Tactic,
        std::sync::Arc<dyn crate::tactic::Tactic>,
        bool,
    )>,
    /// of each call
    nodes: Vec<TmId>,
    ours: antt_tactics::Tactics<'h>,
    /// each call that was made, in any run, with its steps and whether it gave a term
    made: RefCell<Vec<(TmId, u64, bool)>>,
    took: &'h std::cell::Cell<u64>,
}

fn row_of(name: &str, code: &dyn crate::tactic::Tactic) -> Option<Tactic> {
    use crate::tactic::{Mode, ONLY, Place};
    let (form, subjects, reads, matches, leaves_unread) = match code.runs()? {
        Runs::FirstOf => (Form::FirstOf, &[][..], Reads::OfTheRest, false, false),
        Runs::Cap => (
            Form::Cap,
            &[&[true][..]][..],
            Reads::OfTheRest,
            false,
            false,
        ),
        Runs::OrElse => (Form::OrElse, &[][..], Reads::OfTheRest, false, true),
        Runs::Code {
            subjects,
            reads,
            matches,
            leaves_unread,
        } => (Form::Task, subjects, reads, matches, leaves_unread),
    };
    let shape = |(k, it): (usize, &crate::tactic::Shape)| {
        let mut terms = subjects.get(k).copied().unwrap_or_default().iter();
        let takes = |place: &Place| match place {
            Place::Word(_) => None,
            Place::List => Some(Takes::List),
            Place::Term => Some(if terms.next() == Some(&true) {
                Takes::Subject
            } else {
                Takes::Rest
            }),
        };
        Shape {
            takes: it.places.iter().filter_map(takes).collect(),
            only: it.places.first() == Some(&ONLY),
            states: it.mode == Mode::Synth,
        }
    };
    let shapes = Vec::from_iter(code.shapes().iter().enumerate().map(shape));
    Some(Tactic {
        name: name.into(),
        by_hypotheses: shapes.iter().any(|it| it.only),
        shapes,
        form,
        reads,
        matches,
        asks_for_its_goal: code.asks_for_its_goal(),
        takes_constructors: code.takes_constructors(),
        leaves_unread,
        chooses_nothing: code.chooses_nothing(),
        sees_all: code.sees_all(),
        passes_over: code.passes_over_what_is_open(),
    })
}

impl<'h> Calls<'h> {
    pub(super) fn new(
        host: &'h host::Host<'_>,
        tree: &Tree,
        ours: antt_tactics::Tactics<'h>,
    ) -> Calls<'h> {
        let (mut rows, mut nodes) = (
            Vec::<(Item, _, _, _)>::new(),
            vec![TmId::new(0); tree.calls()],
        );
        for node in (0..tree.tms()).map(TmId::new).filter(|_| tree.calls() > 0) {
            let Tm::Call(call) = tree[node] else {
                continue;
            };
            let item = tree[call].tactic;
            nodes[call.ix()] = node;
            if rows.iter().all(|it| it.0 != item)
                && let row = host.row(item)
                && let antt_tree::rows::Kernel::Tactic(number) = row.kernel
            {
                let el = host.el().borrow();
                let ours = el.table.tactic_identity(number).is_empty();
                let again = ours && !el.door.holds_calls && TRY_AGAIN.contains(&&*row.name);
                let code = el.table.tactic(number).clone();
                rows.extend(row_of(&row.name, &*code).map(|row| (item, row, code, again)));
            }
        }
        let made = Default::default();
        Calls {
            rows,
            nodes,
            ours,
            made,
            took: &host.took,
        }
    }
}

impl Calls<'_> {
    /// The dearest calls, one row for a call of the text; none for a call in the header of a block around.
    pub(super) fn dearest(&self, tree: &Tree) -> Vec<crate::elab::DearCall> {
        let from = tree[tree.root()].name.at.start;
        let mut all = self.made.take();
        all.retain(|it| tree.at(it.0).start >= from);
        all.sort_by_key(|it| (std::cmp::Reverse(it.1), tree.at(it.0).start));
        let mut rows = Vec::<crate::elab::DearCall>::new();
        for (node, steps, gave_the_term) in all {
