// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values for variables of any class, all at once, put into a value. A variable that stays keeps its type, but for its dimensions.

use crate::hash::Map;
use crate::machine::{Exact, Machine};
use crate::read::Ren;
use crate::term::{BlankId, Tm};
use crate::value::*;

/// What is put for which level, and what has been made of the values met so far.
#[derive(Default)]
pub struct Puts {
    of: Map<u32, Val>,
    /// of the term variables among these
    binders: Map<u32, u32>,
    added: usize,
    /// the flags of the values that it may change, and of what it puts
    dom: u64,
    range: u64,
    /// the least term variable for which it puts something
    least: u32,
    done: Map<Val, Val>,
    /// no value in `done` names a term variable from this level on, or a dimension beyond these flags
    met: (u32, u64),
}

impl Puts {
    pub fn len(&self) -> usize {
        self.added
    }

    pub fn is_empty(&self) -> bool {
        self.added == 0
    }

    /// (A list may hold another variable of that level, which nothing reads.)
    fn is_for(&self, m: &Machine, x: Val) -> bool {
        self.binders.get(&m.aux(x)) == Some(&m.binder_of(x))
    }

    /// `x` is the variable itself, for which nothing is put yet.
    pub fn add(&mut self, m: &Machine, x: Val, to: Val) {
        let (level, flag) = m.level_of(x);
        if self.dom & OPEN == 0 {
            self.least = u32::MAX;
        }
        let seen = if flag == OPEN {
            self.least = self.least.min(level);
            level < self.met.0
        } else {
            self.met.1 & flag != 0
        };
        if seen {
            (self.done, self.met) = Default::default();
        }
        self.added += 1;
        self.of.insert(level, to);
        if flag == OPEN {
            self.binders.insert(level, m.binder_of(x));
        }
        self.dom |= flag;
        self.range |= to.flags();
    }
}

/// For each value met, a level that is above all term variables in it.
#[derive(Default)]
pub struct Reach(Map<Val, u32>);

impl<'h> Machine<'h> {
    /// Of a variable of any class: its level, and the flag that it gives.
    fn level_of(&self, x: Val) -> (u32, u64) {
        match x.as_imm() {
            Some((_, level)) => (level, atom_bit(level)),
            None if x.tag() == Tag::Dim => (x.atom().expect("a variable"), x.flags()),
            None => (self.aux(x), OPEN),
        }
    }

    pub fn reach(&mut self, v: Val, known: &mut Reach) -> u32 {
        if v.flags() & OPEN == 0 {
            return 0;
        }
        if v.tag() == Tag::Var {
            return self.aux(v) + 1;
        }
        if let Some(&it) = known.0.get(&v) {
            return it;
        }
        self.meter.probe();
        self.meter.walk(1);
        if self.kind(v) != Kind::Link {
            let it = self
                .parts(v)
                .iter()
                .fold(0, |it, p| it.max(self.reach(p, known)));
            known.0.insert(v, it);
            return it;
        }
        let (mut links, mut list) = (Vec::new(), v);
        while self.kind_of(list) == Some(Kind::Link) && !known.0.contains_key(&list) {
            links.push(list);
            list = self.part(list, 0);
        }
        let mut it = self.reach(list, known);
        for link in links.into_iter().rev() {
            it = it.max(self.reach(self.part(link, 1), known));
            known.0.insert(link, it);
        }
        it
    }

    /// Whether one of the variables for which `p` puts something stands in the value, as it is spelled with its solved blanks filled in.
    pub fn names_one_of(
        &mut self,
        v: Val,
        p: &Puts,
        known: &mut Reach,
        seen: &mut crate::hash::Set<Val>,
    ) -> bool {
        let hit = v.flags() & p.dom;
        if hit == 0 || hit == OPEN && self.reach(v, known) <= p.least {
            return false;
        }
        if v.tag() <= Tag::Dim || v.tag() == Tag::Var && hit & ATOMS == 0 {
            return p.of.contains_key(&self.level_of(v).0);
        }
        if !seen.insert(v) {
            return false;
        }
        self.meter.probe();
        self.meter.walk(1);
        let now = self.peek(v);
        if now != v {
            return self.names_one_of(now, p, known, seen);
        }
