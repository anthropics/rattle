












                        at,
                        gave_the_term,
                        steps,
                        tactic: row.name.clone(),
                    .chars()
                    .filter(|it| it.1)
                    .map(|it| it.0),
                    .zip(said)
                    if it.only { "o" } else { "" },
                    if it.states { "!" } else { "" },
                    if takes.is_empty() { "-" } else { &takes },
                    None => {}
                    None if room => rows.push(crate::elab::DearCall {
                    Some(had) => had.gave_the_term |= gave_the_term,
                    String::from_iter(it.takes.iter().map(|it| ['L', 'S', 'R'][*it as usize]));
                    }),
                "machneup"
                "{name}"
                && let antt_tree::rows::Kernel::Tactic(number) = row.kernel
                && let row = host.row(item)
                && let Some(row) = self.tactic(tree[call].tactic)
                (is, form, reads, flags)
                (name, row.form, row.reads, &*said),
                .concat()
                .map_or((PRIM_SRC, name), |it| (DERIVE_SRC, it));
                .position(|it| (it.word, it.says) == (STEPS.word, STEPS.says) && it.default > 0),
                .strip_prefix("Derive.")
                [
                ]
                code.always_ends(),
                code.hands_back_its_proof_unread(),
                continue;
                let again = ours && !el.door.holds_calls && TRY_AGAIN.contains(&&*row.name);
                let code = el.table.tactic(number).clone();
                let el = host.el().borrow();
                let ours = el.table.tactic_identity(number).is_empty();
                let room = rows.len() < crate::elab::Spent::SHOWN;
                let takes =
                match (rows.iter_mut()).find(|it| it.at == at && it.tactic == row.name) {
                row.asks_for_its_goal,
                row.by_hypotheses,
                row.chooses_nothing,
                row.matches,
                row.passes_over,
                row.takes_constructors,
                rows.extend(row_of(&row.name, &*code).map(|row| (item, row, code, again)));
                shapes,
                Takes::Rest
                Takes::Subject
                Vec::from_iter(row.shapes.iter().map(shape)).join(" "),
                }
            &[&[true][..]][..],
            ("assumption", Task, OfTheRest, "che", lists),
            ("cap", Cap, OfTheRest, "n", "S!"),
            ("cc", Task, Applied, "mhp", lists),
            ("first_of", FirstOf, OfTheRest, "", "L"),
            ("grind", Task, OfTheRest, "ch", lists),
            ("grind_qf", Task, OfTheRest, "h", lists),
            ("grw", Task, Applied, "", "LR L"),
            ("hlevel", Task, OfTheRest, "chep", lists),
            ("omega", Task, Applied, "hp", lists),
            ("reify", Task, OfTheRest, "c", "L -"),
            ("rw", Task, Applied, "map", "LS! LR L"),
            ("rw⁻¹", Task, Applied, "map", "LR L"),
            ("search", Task, OfTheRest, "ch", lists),
            ("simp", Task, OfTheRest, "acp", "LS! LR L"),
            (self.rows.iter().find(|it| it.0 == tree[call].tactic)).expect("a tactic");
            );
            );
            );
            ];
            always_ends: code.always_ends(),
            assert!(!(row.leaves_unread || row.sees_all), "{name}");
            assert!(text.contains(&format!("\nabbrev pub {name} ")), "{whole}");
            assert_eq!(
            assert_eq!(
            false,
            false,
            Form::Cap,
            if let Tm::Call(call) = tree[node]
            if rows.iter().all(|it| it.0 != item)
            leaves_unread,
            let (text, name) = name
            let at = crate::elab::shows::told::span(tree.at(node));
            let item = tree[call].tactic;
            let name = whole.strip_prefix(PRIM_PREFIX).expect("of the prelude");
            let row = row_of(name, &*code).expect(name);
            let said = [
            let said = String::from_iter(
            let shape = |it: &Shape| {
            let Tm::Call(call) = tree[node] else {
            made,
            matches,
            nodes,
            nodes[call.ix()] = node;
            only: it.places.first() == Some(&ONLY),
            options: code.options().iter().map(|it| it.default).collect(),
            ours,
            Place::List => Some(Takes::List),
            Place::Term => Some(if terms.next() == Some(&true) {
            Place::Word(_) => None,
            reads,
            Reads::OfTheRest,
            rows,
            run: &|tc, given| code.answer(tc, given),
            states: it.mode == Mode::Synth,
            steps: (code.options().iter())
            subjects,
            takes: it.places.iter().filter_map(takes).collect(),
            took: &host.took,
            tries_again: *again,
            unread: code.hands_back_its_proof_unread(),
            vec![TmId::new(0); tree.calls()],
            Vec::<(Item, _, _, _)>::new(),
            {
            {
            }
            }
            } else {
            }),
            };
            };
        (self.made.borrow_mut()).push((node, self.took.take(), gave));
        ),
        );
        ];
        all.retain(|it| tree.at(it.0).start >= from);
        all.sort_by_key(|it| (std::cmp::Reverse(it.1), tree.at(it.0).start));
        answer
        asks_for_its_goal: code.asks_for_its_goal(),
        assert_eq!(calls.len(), all.len());
        bool,
        by_hypotheses: shapes.iter().any(|it| it.only),
        Calls {
        chooses_nothing: code.chooses_nothing(),
        for ((name, code), (is, form, reads, flags, shapes)) in calls.into_iter().zip(all) {
        for (node, steps, gave_the_term) in all {
        for node in (0..tree.tms()).map(TmId::new).filter(|_| tree.calls() > 0) {
        for whole in antt_tactics::lemmas_named() {
        form,
        host: &'h host::Host<'_>,
        Item,
        leaves_unread,
        let (_, row, code, again) =
        let (mut rows, mut nodes) = (
        let all = [
        let answer = (self.ours).answer((tree, call, tree.at(node)), (row, &code), task, around);
        let calls = Vec::from_iter(prim_tactics().filter(|it| it.1.runs().is_some()));
        let code = antt_tactics::Code {
        let from = tree[tree.root()].name.at.start;
        let gave = matches!(answer.said, Said::Term(_));
        let lists = "L - oL o-";
        let made = Default::default();
        let mut all = self.made.take();
        let mut rows = Vec::<crate::elab::DearCall>::new();
        let mut terms = subjects.get(k).copied().unwrap_or_default().iter();
        let node = self.nodes[call.ix()];
        let takes = |place: &Place| match place {
        matches,
        name: name.into(),
        ours: antt_tactics::Tactics<'h>,
        passes_over: code.passes_over_what_is_open(),
        reads,
        rows
        Runs::Cap => (
        Runs::Code {
        Runs::FirstOf => (Form::FirstOf, &[][..], Reads::OfTheRest, false, false),
        Runs::OrElse => (Form::OrElse, &[][..], Reads::OfTheRest, false, true),
        sees_all: code.sees_all(),
        self.ours.row_ends(row);
        self.rows.iter().find(|it| it.0 == of).map(|it| &it.1)
        Shape {
        shapes,
        std::sync::Arc<dyn crate::tactic::Tactic>,
        Tactic,
        takes_constructors: code.takes_constructors(),
        tree: &Tree,
        use {Form::*, Reads::*};
        }
        }
        }
        }
        }
        }
        } => (Form::Task, subjects, reads, matches, leaves_unread),
        };
        };
    #[test]
    #[test]
    ) -> Calls<'h> {
    )>,
    /// A name that is lost would read as "nothing found".
    /// always `e`nds, leaves its proof `u`nread, `p`asses over what is open; of each shape, `o`nly, `L`ist, `S`ubject, `R`est, and `!` if it states its type.
    /// each call that was made, in any run, with its steps and whether it gave a term
    /// How the core reads a call of each of the prelude's tactics: its form, how entries are read, and `m`atches, `a`sks for its goal, takes `c`onstructors, by `h`ypotheses, chooses `n`othing,
    /// of each call
    /// The dearest calls, one row for a call of the text; none for a call in the header of a block around.
    /// with whether it is one of [`TRY_AGAIN`]
    fn row_ends(&self, row: u32) {
    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer {
    fn tactic(&self, of: Item) -> Option<&Tactic> {
    fn the_prelude_has_the_lemmas_that_tactics_name() {
    fn the_rows_of_the_preludes_tactics() {
    let (form, subjects, reads, matches, leaves_unread) = match code.runs()? {
    let shape = |(k, it): (usize, &crate::tactic::Shape)| {
    let shapes = Vec::from_iter(code.shapes().iter().enumerate().map(shape));
    made: RefCell<Vec<(TmId, u64, bool)>>,
    nodes: Vec<TmId>,
    ours: antt_tactics::Tactics<'h>,
    pub(super) fn dearest(&self, tree: &Tree) -> Vec<crate::elab::DearCall> {
    pub(super) fn new(
    rows: Vec<(
    Some(Tactic {
    took: &'h std::cell::Cell<u64>,
    use crate::tactic::{Mode, ONLY, Place};
    use super::*;
    }
    }
    }
    }
    }
    }
    }
    })
    };
    };
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The tactics that the core is given.
/// The prelude's tactics that may make a last attempt.
const TRY_AGAIN: [&str; 7] = ["rw", "rw⁻¹", "simp", "search", "grw", "cc", "omega"];
fn row_of(name: &str, code: &dyn crate::tactic::Tactic) -> Option<Tactic> {
impl Calls<'_> {
impl Tactics for Calls<'_> {
impl<'h> Calls<'h> {
mod tests {
pub(super) struct Calls<'h> {
use antt_tree::call::{Answer, Around, Form, Reads, Said, Shape, Tactic, Tactics, Takes, Task};
use antt_tree::looks::Looks;
use antt_tree::syntax::{CallId, Tm, TmId};
use antt_tree::{Item, Tree};
use crate::tactic::{Runs, STEPS};
use std::cell::RefCell;
use super::*;
}
}
}
}
}
}
