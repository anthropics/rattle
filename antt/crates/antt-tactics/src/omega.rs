// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `omega` (s4 §4.13): linear arithmetic over the native numbers.

mod atoms;
mod forms;
mod goal;
mod hand;
pub mod kit;
mod lemmas;
mod list;
mod means;
mod proof;
mod read;
mod rules;
mod solve;
mod told;
pub mod write;

use crate::list::Function;
use crate::no::{Class, Part};
use crate::{Given, Made, No, Res, Tc};
use antt_values::{Cx, Limit, Map, Stopped, Tm, Val};
use means::{FUNCTIONS, Later, PAST};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;

/// What search grants for one goal. A goal with many parts has as much.
pub const SHARE: u64 = 3_000_000;
/// The steps that all questions of one search have for lemmas.
const FOR_LEMMAS: u64 = 2_000_000;

/// What one call, or one question of search's, works with.
struct Call<'c, 'a, 'h> {
    tc: &'c mut Tc<'a, 'h>,
    kit: kit::Kit,
    cx: Cx,
    goal: Val,
    for_search: bool,
    /// the count of steps past which a question of search's is given up
    give_up_at: u64,
    known: read::Known,
    proofs: proof::Proofs,
    lemmas: lemmas::Known,
    list: Vec<list::Listed>,
    /// the list's rules and lemmas, once they are read
    listed: Option<Rc<[Rc<rules::Lemma>]>>,
    hand: hand::Hand,
    place: goal::Place,
    plans: goal::Plans,
    later: Later,
    /// a part was not read in which a function at hand may end
    a_function_may_turn: bool,
    /// a field that the look for such a function did not enter
    large: Option<(Cx, Val)>,
    /// By context and statement: the proofs; and by the reading and whether the counts were on, what came of the first means.
    proved: Map<(Val, Val), Tm>,
    bases: Map<(Val, Val, u8, bool), Rc<means::Base>>,
}

impl<'c, 'a, 'h> Call<'c, 'a, 'h> {
    fn new(tc: &'c mut Tc<'a, 'h>, kit: kit::Kit, (cx, goal): (Cx, Val), for_search: bool) -> Self {
        let (known, proofs, lemmas, list, listed, hand) = Default::default();
        let (place, plans, later, a_function_may_turn, large, proved, bases) = Default::default();
        Call {
            tc,
            kit,
            cx,
            goal,
            for_search,
            give_up_at: u64::MAX,
            known,
            proofs,
            lemmas,
            list,
            listed,
            hand,
            place,
            plans,
            later,
            a_function_may_turn,
            large,
            proved,
            bases,
        }
    }

    /// What `work` gives, unless it is seen to have passed these steps. One long computation is left to search, which says so.
    fn on_a_share<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        self.give_up_at = self.tc.steps() + steps;
        let (doing, notes) = (self.tc.doing.clone(), self.tc.notes.len());
        let work = |it: &mut Self| crate::tc::not_too_deep(it, |it| it.tc, work);
        let done = antt_values::view::catch(self, |it| it.tc.m, work);
        match (done, std::mem::replace(&mut self.give_up_at, u64::MAX)) {
            (Ok(None), _) => antt_values::limit::limit(Limit::Nesting),
            (Ok(done), _) => done,
            (Err(Stopped::Broke), 0) => {
                self.tc.doing = doing;
                self.tc.notes.truncate(notes);
                None
            }
            (Err(stopped), _) => stopped.go_on(),
        }
    }

    /// It unwinds as a fault does, with a mark: a limit would be taken for that of an allowance, or end the task.
    fn keeps_to_its_share(&mut self) {
        if self.give_up_at != u64::MAX && self.tc.steps() > self.give_up_at {
            self.give_up_at = 0;
            Stopped::Broke.go_on()
        }
    }

    fn of_search(tc: &'c mut Tc<'a, 'h>, at: (Cx, Val), pieces: &[kit::Piece]) -> Option<Self> {
