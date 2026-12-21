// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The family of types along which an equation carries what is rewritten, and the further tries if the first one is ill typed.

use super::path::Path;
use super::{Call, Step};
use crate::motive::{Found, Search, Target, Turn};
use crate::walk::IN_THE_CASES;
use crate::{Res, Tc};
use antt_values::level::MAX_WRITTEN;
use antt_values::{Cx, DefId, Level, Node, Sort, Tm, Val};

/// The steps of one further try.
const A_TRY: u64 = 1_000_000;

/// A search for the term, which can be varied.
#[derive(Clone)]
pub struct Look {
    /// the call's context with the family's variable
    pub start: Cx,
    pub goal: Val,
    pub target: Target,
    pub opened: Vec<DefId>,
}

/// What a search has found.
pub struct Family {
    pub look: Look,
    pub found: Found,
    /// if it has a body that is well typed
    level: Option<Level>,
    /// how many occurrences the body leaves
    pub left: u64,
    /// the count of steps at which the search ended
    searched: u64,
}

/// The ordinary search for `a : ty`.
pub fn sought(a: Val, ty: Val) -> Target {
    Target {
        a,
        ty,
        late: true,
        held: false,
        only: None,
        plain: false,
    }
}

impl Look {
    /// For `a : ty` in `goal`.
    pub fn new(tc: &mut Tc, goal: Val, (a, ty): (Val, Val), opened: &[DefId]) -> Look {
        Look {
            start: tc.m.assume(tc.cx, ty).0,
            goal,
            target: sought(a, ty),
            opened: opened.to_vec(),
        }
    }

    pub fn search(&self, tc: &Tc) -> Search<'_> {
        Search {
            root: tc.cx,
            start: self.start,
            goal: self.goal,
            target: self.target,
            pattern: None,
            opened: &self.opened,
        }
    }

    fn with(&self, change: impl FnOnce(&mut Target)) -> Look {
        let mut it = self.clone();
        change(&mut it.target);
        it
    }

    pub fn opening(&self, more: &[DefId]) -> Look {
        let mut it = self.clone();
        it.opened.extend(more);
        it
    }

    /// The level of the family, if it is one of Kan types that a term can name.
    fn level(&self, tc: &mut Tc, body: Tm) -> Option<Level> {
        match tc.sort(self.start, body) {
            Ok(Sort::Kan(l)) if tc.m.terms.level_constant(l) <= MAX_WRITTEN => Some(l),
            _ => None,
        }
    }

    fn once(self, tc: &mut Tc) -> Res<Family> {
        let found = self.search(tc).run(tc)?;
        let searched = tc.steps();
        let level = found.body.and_then(|body| self.level(tc, body));
        Ok(Family {
            look: self,
            found,
            level,
            left: 0,
            searched,
        })
    }

    /// Whether the ordinary reading gives a family that is well typed.
    pub fn serves(self, tc: &mut Tc) -> bool {
        self.once(tc).is_ok_and(|it| it.level.is_some())
    }

    /// A stuck term is sought among the arguments of calls that have computed, and then in what these compute to; if that gives no
    /// family, and for any other term, the goal is read in the ordinary way.
    fn first(self, tc: &mut Tc) -> Res<Family> {
        let head = tc.m.force(self.target.a);
        if head.stuck()
            && let Ok(mut one) = self.with(|it| it.only = Some(Turn::First)).once(tc)
            && let Some(body) = one.found.body
        {
            if !one.found.by_arguments {
                return Ok(one);
            }
            if one.level.is_some() {
                let x = tc.m.value_at(self.start, tc.cx.depth);
                let mut look = self.with(|it| it.only = Some(Turn::Second));
                look.goal = tc.left(body, x);
                let two = look.once(tc)?;
                if two.found.body.is_none() {
                    return Ok(one);
                }
                if two.level.is_some() {
