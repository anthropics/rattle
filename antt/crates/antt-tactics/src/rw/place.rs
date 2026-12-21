// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The part of the goal at which an equation's side is read.

use super::Call;
use super::family::{Look, sought};
use super::head::levels_written_again;
use super::open::{Open, is_own};
use super::settle::{OF_ANOTHER_TYPE, Settling};
use super::told::{FOR_WORDS, is_tried};
use crate::added::*;
use crate::matcher::{Binds, Key};
use crate::motive::{Found, Pattern, Search, Target};
use crate::no::{Class, Part};
use crate::walk::IN_THE_CASES;
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, FIRST_BLANK, Set, Val};

/// The instances that are read right, if any is; of these the plain fits, if any is.
fn the_best(found: &Found) -> impl Iterator<Item = &Binds> {
    let rank = |it: &Binds| (it.misread, it.late);
    let best = found.instances.iter().map(rank).min();
    (found.instances.iter()).filter(move |it| Some(rank(it)) == best)
}

/// The pattern for a search that ends at the place which is taken.
fn for_one_place(over: &Pattern, shown: &[BlankId]) -> Pattern {
    let mut it = over.clone();
    let keys = over.terms.iter().map(|it| it.key);
    let keys = keys.filter(|it| matches!(it, Key::Blank(b) if shown.contains(b)));
    it.first_alone = Some(keys.collect());
    it
}

/// The side is one of the pattern's variables and no more.
fn is_bare(tc: &mut Tc, over: &Pattern, side: Val) -> bool {
    let side = tc.fold(side);
    let Some(spine) = tc.spine(side) else {
        return false;
    };
    let key = tc.key_of(spine.head);
    let its = |it: &crate::matcher::Var| Some(it.key) == key;
    (over.terms.iter().find(|it| its(it))).is_some_and(|it| spine.frames.len() as u32 == it.own)
}

impl Call {
    /// If a last try has served and no last term follows, no entry without a hole may leave a level open: nothing would tell it.
    /// The refusal stands at an equation: for a given, at the first.
    pub fn levels_have_closed(&self, tc: &mut Tc) -> Res {
        if !self.by_a_last_try {
            return Ok(());
        }
        let equations = (self.list.equations.iter().enumerate()).map(|(k, it)| (k, &it.entry));
        for (k, it) in equations.chain(self.list.givens.iter().map(|it| (0, &it.entry))) {
            if it.blanks.iter().all(|it| it.1 != For::Hole)
                && let Some(&p) = tc.pattern_of(&[], it.term).levels.first()
            {
                let level = tc.m.level_param(p);
                let shown = (tc.cx, tc.m.universe_at(level), "Type");
                return Err(self.path_is_open(tc, k, shown, Err(p)));
            }
        }
        Ok(())
    }
}

impl Settling<'_> {
    fn search(&self, tc: &mut Tc, over: &Pattern, (a, ty): (Val, Val), late: bool) -> Res<Found> {
        let target = Target {
            late,
            ..sought(a, ty)
        };
        let search = Search {
            root: tc.cx,
            start: tc.cx,
            goal: self.call.whole,
            target,
            pattern: Some(over),
            opened: &self.call.list.opened,
        };
        let before = std::mem::replace(&mut tc.doing, self.call.doing(self.k));
        let found = search.run(tc);
        tc.doing = before;
        found
    }

    /// Under these notes, which have been held: `Some(true)`, a plain fit with nothing waiting; `Some(false)`, each plain fit waits; else none.
    /// A side that the notes close counts as `Some(true)` if it occurs at all.
    pub fn applies(&self, tc: &mut Tc, over: &Pattern, noted: &Binds) -> Option<bool> {
        let side = [self.path.from, self.path.at];
        let [a, ty] = side.map(|v| tc.noted_in(tc.cx, v, over, &noted.terms, &noted.levels));
        if !tc.is_open(tc.cx, a) {
            let look = Look::new(tc, self.call.whole, (a, ty), &self.call.list.opened);
            return look.search(tc).run(tc).ok()?.body.map(|_| true);
        }
        let mut rest = over.clone();
        rest.terms.retain(|it| noted.of(it.key).is_none());
        (rest.levels).retain(|&p| noted.levels.iter().all(|it| it.0 != p));
        for var in &mut rest.terms {
            var.ty = tc.noted_in(tc.cx, var.ty, over, &noted.terms, &noted.levels);
        }
        if is_bare(tc, &rest, a) {
            return None;
        }
        let found = self.search(tc, &rest, (a, ty), true).ok()?;
        let plain = found.instances.iter().filter(|it| !it.late);
        plain.map(|it| it.waiting.is_empty()).max()
    }

    /// Reads what the side leaves open off the goal. `compared`: the list has gone first, and a place is
    /// sought only if the side shows nothing but arguments.
    pub fn place(&mut self, tc: &mut Tc, compared: bool) -> Res {
        if self.args.is_empty() {
            return self.by_levels(tc);
        }
        loop {
            let (open, side) = (self.open(tc), (self.path.from, self.path.at));
            let shown = tc.open_blanks(side.0);
            let an_argument = |b: &BlankId| open.iter().any(|it| it.blank == *b);
            if shown.is_empty() || compared && !shown.iter().all(an_argument) {
                return Ok(());
            }
            let mut over = for_one_place(&self.pattern(tc), &shown);
            over.under_binders = true;
            if is_bare(tc, &over, side.0) {
                if self.goes_on(tc, true)? {
                    continue;
                }
                if let Some((open, shown)) = tc.hangs_on(side.0) {
                    return Err(self.call.path_is_open(
                        tc,
                        self.k,
                        (tc.cx, shown, "Endpoint"),
                        open,
                    ));
                }
                let (kind, code) = (
                    Kind::RewriteUndetermined,
                    "rw-side-to-find-is-a-bare-variable",
                );
                return Err(self.call.no(kind, Class::EntryUnusable, code, self.at));
            }
            let told = match self.args.iter().any(|it| it.stands == For::Guard) {
                true => levels_written_again(tc, self.call.list.equations[self.k].entry.term),
                false => Vec::new(),
            };
            over.levels.retain(|p| !told.contains(p));
            let found = self.search(tc, &over, side, true)?;
            let road = std::mem::take(&mut tc.matcher.other_roads.on);
            let rank = |it: &(usize, &Binds)| {
                let untyped =
                    |&key: &Key| it.1.of(key).and_then(|v| tc.type_in(tc.cx, v)).is_none();
                let (it, waits) = (it.1, !it.1.waiting.is_empty());
                (
                    waits,
                    waits && (it.doubtful || it.waiting.iter().any(untyped)),
                )
            };
            let Some((nth, best)) = the_best(&found).enumerate().min_by_key(rank) else {
                if self.waits_on_its_text(tc, &open, &shown) && self.goes_on(tc, true)? {
                    continue;
                }
                return Err(self.no_place(tc, &over, &found));
            };
            if !best.waiting.is_empty() && self.fills_beside(tc, &found)? {
                self.records(tc, true)?;
                continue;
            }
            self.call.by_a_last_try |= road;
            self.tells(tc, &over, (nth, best), road);
            return self.takes_place(tc, &open, best);
        }
    }

    /// The side shows a blank of the task that is no open argument, or an argument whose type names a check.
    fn waits_on_its_text(&self, tc: &mut Tc, open: &[Open], shown: &[BlankId]) -> bool {
        let checks = self.that_wait(tc, For::Check);
