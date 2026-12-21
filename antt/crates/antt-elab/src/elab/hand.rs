// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A [`Table`] for another thread ([`Table::hand`]), and the table as it stood at a group's place in its module ([`Stand`]).
#![allow(
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    reason = "the table's own code"
)]

use super::{Global, GroupBinds, KernelRef, Shared, Table};
use crate::ast::GlobalId;
use antt_terms::Globals;
use antt_terms::globals::{DataName, ItemRef};
use antt_terms::syntax::DefId;
use std::sync::{Arc, PoisonError};

impl std::ops::Deref for Table {
    type Target = Shared;

    fn deref(&self) -> &Shared {
        &self.shared
    }
}

impl std::ops::DerefMut for Table {
    fn deref_mut(&mut self) -> &mut Shared {
        Arc::get_mut(&mut self.shared).expect(
            "internal error: the elaborator's table was to be written while another thread reads it; this is a bug in antt, not in the file being checked: please report this",
        )
    }
}

/// Of a row: the stamps ([`Table::stamp`]) of its fill and, with the number under which it waited, of its settling.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Came {
    pub filled: u32,
    pub settled: Option<(u32, u32)>,
    pub promised: bool,
    /// it came with a load by need
    pub loaded: bool,
}

/// The first and the last of a hand's own definitions when the index was brought up to date, if it was, and the answers since.
pub(super) type ShownSoFar = (
    Option<([Option<ItemRef>; 2], usize)>,
    crate::hash::Map<DefId, [bool; 2]>,
);

/// What the kernel's hand has admitted and not yet published.
fn tail_of(globals: &Globals) -> &[ItemRef] {
    globals.tail()
}

/// Names, each with the stamp under which it first came.
#[derive(Debug, Default)]
pub(crate) struct Since(std::collections::BTreeMap<String, u32>);

impl Since {
    /// Adds `name` at `now`, and says whether it was not there then.
    pub(super) fn gets(&mut self, name: &str, now: u32) -> bool {
        match self.0.get_mut(name) {
            Some(at) => std::mem::replace(at, now.min(*at)) > now,
            None => self.0.insert(name.to_string(), now).is_none(),
        }
    }
}

/// The last stamp that is in view.
#[derive(Clone, Copy, Debug)]
pub(super) struct Cut {
    stamp: u32,
    /// items of cached modules are in view whenever they were loaded ([`Table::begins_to_load`])
    all_that_is_loaded: bool,
}

/// Where a table stands ([`Table::stand`]): how far it had come, and what it held of the group in hand.
#[derive(Clone, Debug)]
pub(crate) struct Stand {
    cut: Option<Cut>,
    ways: antt_text::show::Ways,
    operators: Arc<[Arc<str>]>,
    fixities: Arc<[(Arc<str>, antt_text::show::Fixity)]>,
    openers: Arc<[String]>,
    holes: super::meta::HolesOfTheText,
    header: Arc<super::Header>,
    header_rebound: Vec<String>,
    group_bound: Vec<Arc<GroupBinds>>,
}

impl Table {
    /// A table for another thread, over the same rows. Until it is dropped no table of the session can be written.
    pub(crate) fn hand(&mut self, globals: &Globals) -> Table {
        if Arc::strong_count(&self.shared) == 1 {
            self.index_data(globals);
            if self.is_a_part {
                self.tells(&mut self.common.shown_calls_to_write());
            }
        }
        Table {
            shared: Arc::clone(&self.shared),
            common: Arc::clone(&self.common),
            home: self.home.clone(),
            implicits_shown: self.implicits_shown,
            header: self.header.clone(),
            is_a_hand: true,
            now: self.now,
            ..Table::default()
        }
    }

    /// Where the table stands now. What is written from now on is out of that stand's view.
    pub(crate) fn stand(&mut self) -> Stand {
        self.log.stands = true;
        let cut = self.cut.unwrap_or(Cut {
            stamp: self.now,
            all_that_is_loaded: false,
        });
        self.now += 1;
        Stand {
            cut: Some(cut),
            ways: self.home.ways.clone(),
            operators: self.home.operators.clone(),
            fixities: self.home.fixities.clone(),
            openers: self.home.openers.clone(),
            holes: self.holes_of_the_group.clone(),
            header: self.header.clone(),
            header_rebound: self.header_rebound.clone(),
            group_bound: self.group_bound.clone(),
        }
    }

    /// No stand is held any more.
    pub(crate) fn no_stand_is_held(&mut self) {
        self.log.stands = false;
        self.came_lately = Default::default();
    }

    /// From now on the table answers as it did at `at`, and what is written counts as written there. It returns where the table stood, to go back by.
    pub(crate) fn stand_at(&mut self, mut at: Stand) -> Stand {
        use std::mem::swap;
        swap(&mut self.cut, &mut at.cut);
        swap(&mut self.home.ways, &mut at.ways);
        swap(&mut self.home.operators, &mut at.operators);
        swap(&mut self.home.fixities, &mut at.fixities);
        swap(&mut self.home.openers, &mut at.openers);
        swap(&mut self.holes_of_the_group, &mut at.holes);
        swap(&mut self.header, &mut at.header);
        swap(&mut self.header_rebound, &mut at.header_rebound);
        swap(&mut self.group_bound, &mut at.group_bound);
        at
    }

    /// The filled row `g` may yet change ([`Table::break_promise`]), so each look at it is noted ([`Table::promised_looks`]).
    /// `items`: the kernel's, which the index of functions by cases reads when they are installed.
    pub(crate) fn promise(&mut self, g: GlobalId, items: &[DefId]) {
        self.common.shown_calls_to_write().sets_apart(items);
        let now = self.stamp();
        (self.came_lately).extend(items.iter().map(|d| (ItemRef::Def(*d), now)));
        self.marks(g, true);
    }

    /// The filled row `g`, for whoever keeps or breaks its promise.
    pub(crate) fn whatever_the_stand(&self, g: GlobalId) -> &Global {
        self.rows[self.at(g)].get().expect("filled")
    }

    /// Where the term arena stood at the definition's place in its text, if it came into the kernel later.
    pub fn out_of_turn(&self, d: DefId) -> Option<u32> {
        self.out_of_turn.get(&d).copied()
    }

    pub(crate) fn came_out_of_turn(&mut self, d: DefId, at: u32) {
        self.out_of_turn.insert(d, at);
    }

    /// The promised row `g` stays as it is.
    pub(crate) fn keep(&mut self, g: GlobalId) {
        self.marks(g, false);
    }

    /// The promised row `g` becomes `now`. The hashes of the sets that were filled after it are worked out anew.
    pub(crate) fn break_promise(&mut self, g: GlobalId, now: Global) {
        self.marks(g, false);
        let (kernel, in_a_block) = (now.kernel, !now.module.blocks.is_empty());
        let was = std::mem::replace(self.row_mut(g), now).kernel;
        self.stands_no_more_for(g, was);
        self.lists_the_row_of(g, kernel, in_a_block);
        let all: &mut Shared = self;
        for later in all.entered.iter().rev().take_while(|it| **it != g) {
            let at = (later.0 - all.first) as usize;
            if all.rows[at]
                .get()
                .is_some_and(|row| row.set.if_found().is_ok_and(|it| !it.is_empty()))
            {
                all.memo[at].rhash.take();
            }
        }
    }

    fn marks(&mut self, g: GlobalId, promised: bool) {
        let (now, at) = (self.stamp(), self.at(g));
        let all: &mut Shared = self;
        all.came[at].filled = now;
