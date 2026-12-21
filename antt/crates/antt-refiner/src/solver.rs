// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blanks and unification for a tactic's task, which has a machine of its own and no text.

use crate::unify::{self, Compared};
use crate::wait::{Late, On, Role, Site};
use crate::{Cx, El};
use antt_tree::call::{Answer, Around, Tactic, Tactics, Task};
use antt_tree::finding::{BlankOrigin, LevelOrigin};
use antt_tree::looks::Looks;
use antt_tree::made::{Ask, Mode};
use antt_tree::syntax::CallId;
use antt_tree::{Item, Place, Tree};
use antt_values::{self as values, BlankId, Level, Machine, Tm, Val};
use std::mem::swap;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

pub(crate) struct NoCalls;

impl Tactics for NoCalls {
    fn tactic(&self, _: Item) -> Option<&Tactic> {
        None
    }
    fn run(&self, _: &Tree, _: CallId, _: &Task, _: &mut dyn Around) -> Answer {
        unreachable!("there is no text")
    }
}

#[derive(Default)]
struct Kept {
    w: crate::wait::Waiting,
    told: crate::told::Told,
    levels: crate::levels::State,
    unifier: unify::State,
}

#[derive(Default)]
pub struct Solver {
    kept: Kept,
    /// what a comparison has waited for that may not be solved here: a blank, or a level's number
    pub waited_for: Vec<Result<BlankId, u32>>,
}

impl Solver {
    fn with<T>(
        &mut self,
        m: &mut Machine,
        looks: &dyn Looks,
        k: values::Cx,
        work: impl FnOnce(&mut El, Cx) -> T,
    ) -> T {
        let (tree, kept) = (Tree::default(), &mut self.kept);
        let mode = Mode {
            ask: Ask::Whole,
            allow_holes: false,
            hovers: false,
            asked: Default::default(),
            advice: true,
            probe: None,
            steps: u64::MAX,
            bytes: 0,
            floor: 0,
        };
        let mut el = El::new(m, &tree, looks, &NoCalls, &mode, Default::default());
        let mut trade = |el: &mut El| {
            swap(&mut el.w, &mut kept.w);
            swap(&mut el.told, &mut kept.told);
            swap(&mut el.levels, &mut kept.levels);
            swap(&mut el.unifier, &mut kept.unifier);
        };
