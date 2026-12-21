// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which premises of the instances in scope can lead back to themselves (s4 §4.11a, K5).

use crate::keys::OWN;
use crate::look::PLAIN;
use crate::{Cx, El};
use antt_tree::looks::blindly;
use antt_tree::rows::{Implicit, Kernel};
use antt_tree::syntax::{Tm as Text, TmId};
use antt_tree::{Item, Place};
use antt_values::conv::{Conv, Reads};
use antt_values::hash::{Map, Set};
use antt_values::kept::{fact, of_item};
use antt_values::view::catch;
use antt_values::{BitSet, DefId, Held, Lenv, Limit, Node, Stopped, Val, View};
use std::cell::{Cell, OnceCell};
use std::collections::VecDeque;
use std::mem::take;
use std::ops::Range;
use std::rc::Rc;

/// A premise's type, the instance's end, its variable, and the level above all of them.
type Values = ([Val; 3], u32);

pub struct Premise {
    of: At,
    /// The instance is read alike by all groups. With the number of its premises.
    item: Option<(Item, DefId, usize)>,
    /// a question was not answered aside, and no other is put
    here: Cell<bool>,
    text: OnceCell<Values>,
    /// each goal that the instance fits says what it is
    said: OnceCell<bool>,
    shape: OnceCell<u32>,
    /// it is not said, and speaks of just what the instance's end does
    level: OnceCell<bool>,
    /// the heads of the instance's end, as far as they have been looked at
    seen: OnceCell<Option<u32>>,
}

/// The questions about the premises of an instance: two of all, and one of each.
const SAID: usize = 0;
const LEVEL: usize = 1;
const SHAPES: usize = 2;

/// In place of a set that takes more than a word.
const WIDE: u64 = u64::MAX;

type Asked<'a> = (Cx, &'a Premise, Place);

/// An instance, and the number of a premise.
type At = (TmId, u32);

#[derive(Default)]
pub struct State {
    /// by the names in scope, and the name
    premises: Map<(u32, TmId), Rc<[Premise]>>,
    /// Premises with the same keys are of one shape, which is the place of the first one's.
    shape_of: Map<Vec<u64>, u32>,
    /// by the names in scope, whether only level steps count, and a shape: the first of the shapes that lead to one another, and the
    /// names that may fill them
    rings: Map<(u32, bool, u32), (u32, Rc<Set<TmId>>)>,
    /// by the names in scope and a head: those that may meet it, by the heads of their first parts (0: none decides; 1: whichever)
    by_head: Map<(u32, [u64; 2]), Vec<TmId>>,
    /// by the names in scope, a shape and a name: [`El::names_on_the_way`]
    ways: Map<(u32, u32, TmId), Vec<TmId>>,
    /// [`El::others_of`]
    others: Map<u64, BitSet>,
    /// the heads of which the finding under way has asked that
    asked: Option<Vec<u64>>,
    pub reach: antt_values::Reach,
    /// what binds dimensions, with what stands under them
    pub lines: Map<Val, Val>,
}

impl El<'_, '_> {
    /// The variable is an argument of a record or data type, with nothing but type formers above it.
    fn is_said_in(&mut self, form: Val, x: Val, seen: &mut Set<Val>) -> bool {
        self.m.deeper();
        let parts = match self.m.view(form) {
            View::Data(.., args) | View::Record(.., args) => args.to_vec(),
            View::Pi(..) | View::RecTy(..) => self.under_former([OWN - 1, 0], form),
            _ => return form == x,
        };
        parts.contains(&x)
            || parts.into_iter().any(|it| {
                seen.insert(it) && self.m.reach(it, &mut self.ends.reach) > self.m.aux(x) && {
                    let it = self.key_at(it, false).1;
                    self.is_said_in(it, x, seen)
                }
            })
    }

    /// The places in `⦃ ⦄` of the record, data type or definition that this head names.
    pub fn others_of(&mut self, head: u64) -> &BitSet {
        self.ends.asked.iter_mut().for_each(|it| it.push(head));
        if !self.ends.others.contains_key(&head) {
            let row = self.item_of(head).and_then(|of| self.sees.row_of(of));
            let places = row.map_or(&[][..], |g| &self.sees.row(g).telescope[..]);
            let other = |&k: &usize| matches!(&places[k], Some(it) if it.instance);
            (self.ends.others).insert(head, (0..places.len()).filter(other).collect());
        }
        &self.ends.others[&head]
    }

    /// What `find` makes of the premises of an instance that is read alike by all groups. It is question number `which`.
    fn of_premises(
        &mut self,
        (cx, it, at): Asked,
        which: usize,
        find: impl Fn(&mut Self, &[Values]) -> Vec<u64> + Copy,
    ) -> Option<Range<usize>> {
        let (g, d, all) = it.item.filter(|_| !it.here.get())?;
        let mut aside = |lasts: bool| {
            let find = |el: &mut Self, held| el.found_aside((g, d, held), find);
            let question = fact(g.0, which, if lasts { SHAPES + all } else { 0 })?;
            let [from, to] = of_item(self, |el| el.m, (question, d, cx.k.held()), find)?;
            let to = to as usize - 1;
            let looked = to - 2 * self.m.of_items.keys[to] as usize;
            let same = (looked..to).step_by(2).all(|k| {
                let [head, places] = [k, k + 1].map(|k| self.m.of_items.keys[k]);
                self.others_of(head).as_word().unwrap_or(WIDE) == places
            });
            Some(same.then_some(from as usize..looked))
        };
        // (another group may have seen other rows)
        let found = aside(true).and_then(|it| it.or_else(|| aside(false)?));
        let found = found.filter(|it| !it.is_empty());
        if found.is_none() {
            (self.premises_of(cx, it.of.0, at).iter()).for_each(|it| it.here.set(true));
        }
        found
    }

    /// Whether it is said, or level. Of an instance that is read alike this is found for all premises at once.
    fn is_so(&mut self, it: Asked, which: usize) -> bool {
        let known = [&it.1.said, &it.1.level][which];
        if let Some(&known) = known.get() {
            return known;
        }
        let each = |el: &mut Self, all: &[Values]| {
            let each = |&it| match el.is_said_by(it) {
                true => 1 << SAID,
                false => u64::from(which == LEVEL && el.is_level_by(it)) << LEVEL,
            };
            all.iter().map(each).collect()
        };
        if let Some(words) = self.of_premises(it, which, each) {
            let all = self.premises_of(it.0, it.1.of.0, it.2);
            for (other, &word) in all.iter().zip(&self.m.of_items.keys[words]) {
                _ = other.said.set(word == 1 << SAID);
                _ = (which == LEVEL).then(|| other.level.set(word == 1 << LEVEL));
            }
        }
        if known.get().is_none() {
            let values = self.values_of(it);
            let said = *it.1.said.get_or_init(|| self.is_said_by(values));
            _ = known.set(which == LEVEL && !said && self.is_level_by(values));
        }
        known.get() == Some(&true)
    }

    fn values_of(&mut self, (cx, it, at): Asked) -> Values {
        if it.text.get().is_none() {
            let read = self.premises_read(cx, it.of.0, at);
            let all = self.premises_of(cx, it.of.0, at);
            all.iter().zip(read).for_each(|it| _ = it.0.text.set(it.1));
        }
        *it.text.get().expect("a premise as it is written")
    }

    /// Nothing, if it is too dear or a row is too wide. With the heads whose rows it has looked at, each with what they show, and their number.
    fn found_aside(
        &mut self,
        (g, d, held): (Item, DefId, Held),
        find: impl Fn(&mut Self, &[Values]) -> Vec<u64>,
    ) -> [u64; 2] {
        let (reach, row) = (take(&mut self.ends.reach), self.looks.row(g));
        self.ends.asked = Some(Vec::new());
        let found = catch(
            self,
            |el| el.m,
            |el| {
                let levels = vec![el.m.level_nat(0); row.level_names.len()];
                let (ty, levels) = (el.m.type_text(d), el.m.levels(&levels));
                let ty = el.m.closed(Lenv::new(levels, held), ty);
                let places = (row.telescope.iter()).map(|it| matches!(it, Some(it) if it.instance));
                let all = el.premises_in(ty, places.collect());
                blindly(el, |el| &mut el.looks, |el| find(el, &all))
            },
        );
        self.ends.reach = reach;
        let mut asked = self.ends.asked.take().unwrap_or_default();
        let mut words = found.unwrap_or_else(|stopped| match stopped {
            Stopped::Limit(Limit::Steps) => Vec::new(),
            _ => stopped.go_on(),
        });
        asked.sort_unstable();
        asked.dedup();
        let shown = |head| [head, self.ends.others[&head].as_word().unwrap_or(WIDE)];
        if asked.iter().any(|&it| shown(it)[1] == WIDE) {
            words.clear();
        }
        words.extend(asked.iter().flat_map(|&it| shown(it)));
        words.push(asked.len() as u64);
        let from = self.m.of_items.keys.len();
        self.m.of_items.keys.extend(words);
        [from, self.m.of_items.keys.len()].map(|n| n as u64)
    }

    fn is_said_by(&mut self, ([ty, end, x], own): Values) -> bool {
        self.is_said_in(end, x, &mut Set::default())
            && Conv::new(self.m).is_read(own, ty) != Reads::AtMostOne
    }

    fn is_level_by(&mut self, ([ty, end, _], own): Values) -> bool {
        // (the ends of their paths may be bound in a goal, or not)
        [OWN, own].into_iter().any(|bound| {
            let [end, its] = [end, ty].map(|it| self.statement(it, [bound, own]));
            self.speak_alike(own, [&end, &its])
        })
    }

    pub fn the_end_says(&mut self, it: Asked) -> bool {
        self.is_so(it, SAID)
    }

    /// If a use of the name passes nothing here, and its type as it is written binds all that it has in `⦃ ⦄`.
    fn read_alike(&mut self, name: TmId) -> Option<(Item, DefId, usize)> {
        let Text::Global(g, passes) = self.tree[name] else {
            return None;
        };
        let row = self.looks.row(g);
        let shared = row.shared_with(&self.looks.around().blocks);
        let (Kernel::Def(d) | Kernel::Sealed(d), (0, 0), true, Some(_)) = (
            row.kernel,
            shared.unwrap_or_default(),
            passes.steps.is_empty() && !PLAIN,
