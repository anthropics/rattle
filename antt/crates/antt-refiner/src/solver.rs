










                found => matches!(found, Ok(Compared::Held)).then_some(true),
                Ok(Compared::Waits) => el.hold_with_all_means(mark).ok(),
                On::Blank(b) => el.m.is_frozen(b).then_some(Ok(b)),
                On::Level(p) => el.m.level_is_frozen(p).then_some(Err(p)),
            (whole, left.flat_map(|it| it.3).find_map(frozen))
            advice: true,
            allow_holes: false,
            ask: Ask::Whole,
            asked: Default::default(),
            bytes: 0,
            el.blank(cx, ty, at, BlankOrigin::Written, role)
            el.level_blank(at, LevelOrigin::Written)
            el.m.thaw(frozen);
            el.w.break_off();
            floor: 0,
            hovers: false,
            let (at, late, mark) = (Place::default(), Late::Types, el.mark());
            let found = match el.compare(Site::new(cx, at, late), ty, a, b, false) {
            let frozen = |on| match on {
            let left = el.still_waiting(mark);
            let left = left.into_iter().filter(|_| found.is_some());
            let whole = found == Some(true) && left.is_empty();
            probe: None,
            steps: u64::MAX,
            swap(&mut el.levels, &mut kept.levels);
            swap(&mut el.told, &mut kept.told);
            swap(&mut el.unifier, &mut kept.unifier);
            swap(&mut el.w, &mut kept.w);
            };
            };
        &mut self,
        &mut self,
        &mut self,
        (b, out.tm, out.val)
        (k, ty): (values::Cx, Val),
        [a, b]: [Val; 2],
        _ = self.with(m, looks, k, |el, _| unify::give_units(el, 0));
        at: Place,
        done.unwrap_or_else(|stopped| resume_unwind(stopped))
        el.m.thaw(frozen);
        held
        if done.is_err() {
        k: values::Cx,
        k: values::Cx,
        let (b, out) = self.with(m, looks, k, |el, cx| {
        let (held, frozen) = self.with(m, looks, k, |el, cx| {
        let (tree, kept) = (Tree::default(), &mut self.kept);
        let cx = el.with_values(Cx::EMPTY, k);
        let done = catch_unwind(AssertUnwindSafe(|| work(&mut el, cx)));
        let frozen = el.m.freeze();
        let k = values::Cx::empty(values::Lenv::NONE);
        let k = values::Cx::empty(values::Lenv::NONE);
        let mode = Mode {
        let mut el = El::new(m, &tree, looks, &NoCalls, &mode, Default::default());
        let mut trade = |el: &mut El| {
        let role = if solvable { Role::Free } else { Role::Hole };
        looks: &dyn Looks,
        looks: &dyn Looks,
        looks: &dyn Looks,
        m: &mut Machine,
        m: &mut Machine,
        m: &mut Machine,
        None
        self.waited_for.extend(frozen);
        self.with(m, looks, k, |el, _| {
        solvable: bool,
        trade(&mut el);
        trade(&mut el);
        ty: Option<Val>,
        unreachable!("there is no text")
        work: impl FnOnce(&mut El, Cx) -> T,
        }
        })
        });
        });
        };
        };
    #[must_use]
    ) -> (BlankId, Tm, Val) {
    ) -> bool {
    ) -> T {
    /// `solvable`: else it is a hole, or stands for what others decide.
    /// what a comparison has waited for that may not be solved here: a blank, or a level's number
    /// Whether the comparison has held, with no part left that waits.
    fn run(&self, _: &Tree, _: CallId, _: &Task, _: &mut dyn Around) -> Answer {
    fn tactic(&self, _: Item) -> Option<&Tactic> {
    fn with<T>(
    kept: Kept,
    levels: crate::levels::State,
    pub fn blank(
    pub fn give_units(&mut self, m: &mut Machine, looks: &dyn Looks) {
    pub fn level(&mut self, m: &mut Machine, looks: &dyn Looks, at: Place) -> Level {
    pub fn unify(
    pub waited_for: Vec<Result<BlankId, u32>>,
    told: crate::told::Told,
    unifier: unify::State,
    w: crate::wait::Waiting,
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Blanks and unification for a tactic's task, which has a machine of its own and no text.
impl Solver {
impl Tactics for NoCalls {
pub struct Solver {
pub(crate) struct NoCalls;
struct Kept {
use antt_tree::call::{Answer, Around, Tactic, Tactics, Task};
use antt_tree::finding::{BlankOrigin, LevelOrigin};
use antt_tree::looks::Looks;
use antt_tree::made::{Ask, Mode};
use antt_tree::syntax::CallId;
use antt_tree::{Item, Place, Tree};
use antt_values::{self as values, BlankId, Level, Machine, Tm, Val};
use crate::unify::{self, Compared};
use crate::wait::{Late, On, Role, Site};
use crate::{Cx, El};
use std::mem::swap;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
}
}
}
}
