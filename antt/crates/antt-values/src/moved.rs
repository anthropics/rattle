















                    .any(|x| self.names_one_of(x, p, known, seen))
                    done.clear();
                .any(|x| self.names_one_of(x, p, known, seen)),
                .fold(0, |it, p| it.max(self.reach(p, known)));
                .iter()
                .iter()
                .parts(v)
                .parts(v)
                // (a solution may hold a list in which the blank is a let's value)
                // (the binder is to be a function of the body: see `fresh_for`)
                all.into_iter()
                at.list = self.put(at.list, p, known);
                break;
                if done.len() > 1 << 18 {
                let all = self.entries_from(v, 0);
                let body = self.inst_dim_clo(v, Val::dim(z));
                let body = self.put(body, p, known);
                let body = self.subst(body, s);
                let mut at = self.place_of(v);
                let own = self.fresh_beside(body, z);
                let place = |m: &mut Self, l| to(l).map(|to| m.out().var(r.dst - 1 - to));
                let s = self.substitution(&mut [(z, Val::dim(own))], crate::held::Held::NONE);
                let to = |l| r.extra.get(l).filter(|&to| to < r.dst);
                let v = self.inst_dim_clo(v, Val::dim(z));
                let v = self.open(v);
                let v = self.open(v);
                let z = self.fresh(v.flags() | p.dom | p.range);
                let z = self.fresh(v.flags() | p.dom);
                None => {}
                None if hit & ATOMS == 0 => return v,
                return self.blank(BlankId(aux), at);
                return self.dim_clo(own, body, crate::cof::Subst::ID);
                return self.put(v, p, known);
                self.moved_with(t, [from, r.dst, r.prefix], &place, (r.stamp, done))
                self.names_one_of(v, p, known, seen)
                self.names_one_of(v, p, known, seen)
                Some(&to) => return to,
                }
            (self.done, self.met) = Default::default();
            _ => self
            _ => self.remade(v, new),
            _ => {}
            _ if new.same(parts) => v,
            Blank => {
            DimClo => {
            Elim => self.elim(aux, new.get(1), new.from(2), new.get(0)),
            false => self.fresh_for(v).max(z),
            false => {
            if hit == 0 || hit == OPEN && self.reach(list, known) <= p.least {
            it = it.max(self.reach(self.part(link, 1), known));
            Kind::DimClo => {
            Kind::Link => {
            Kind::Moved => {
            Kind::Var if p.is_for(self, v) => true,
            known.0.insert(link, it);
            known.0.insert(v, it);
            let hit = list.flags() & p.dom;
            let it = self
            let part = self.put(part, p, known);
            let v = self.put(self.part(old, 1), p, known);
            level < self.met.0
            Link => return self.put_in_list(v, p, known),
            links.push(list);
            links.push(list);
            list = self.link(list, v, self.aux(old) >> 24);
            list = self.part(list, 0);
            list = self.part(list, 0);
            Moved => {
            None => (self.aux(x), OPEN),
            None if x.tag() == Tag::Dim => (x.atom().expect("a variable"), x.flags()),
            p.done.insert(old, list);
            return *p.of.get(&self.level_of(v).0).unwrap_or(&v);
            return 0;
            return done;
            return false;
            return false;
            return it;
            return it;
            return p.of.contains_key(&self.level_of(v).0);
            return self.aux(v) + 1;
            return self.names_one_of(now, p, known, seen);
            return v;
            return v;
            self.binders.insert(level, m.binder_of(x));
            self.least = self.least.min(level);
            self.least = u32::MAX;
            self.met.1 & flag != 0
            self.meter.walk(1);
            self.push(part);
            Some((_, level)) => (level, atom_bit(level)),
            true => Some(self.shift(t, r.dst - from)),
            true => z,
            Var => match p.of.get(&aux).filter(|_| p.is_for(self, v)) {
            }
            }
            }
            }
            }
            }
            }
            }
            },
        &mut self,
        done
        done
        for link in links.into_iter().rev() {
        for old in links.into_iter().rev() {
        for part in parts.iter() {
        if !seen.insert(v) {
        if flag == OPEN {
        if hit == 0 {
        if hit == 0 || hit == OPEN && self.reach(v, known) <= p.least {
        if hit == OPEN && reach <= p.least {
        if let Some(&done) = p.done.get(&v) {
        if let Some(&it) = known.0.get(&v) {
        if now != v {
        if seen {
        if self.dom & OPEN == 0 {
        if self.kind(v) != Kind::Link {
        if v.flags() & OPEN == 0 {
        if v.tag() <= Tag::Dim {
        if v.tag() <= Tag::Dim || v.tag() == Tag::Var && hit & ATOMS == 0 {
        if v.tag() == Tag::Var {
        it
        known: &mut Reach,
        let (kind, aux, parts, mark) = (self.kind(v), self.aux(v), self.parts(v), self.sp);
        let (level, flag) = m.level_of(x);
        let (mut links, mut list) = (Vec::new(), v);
        let done = match kind {
        let done = self.put_anew(v, hit, p, known);
        let hit = v.flags() & p.dom;
        let hit = v.flags() & p.dom;
        let mut it = self.reach(list, known);
        let mut links = Vec::new();
        let new = self.pushed(mark);
        let now = self.peek(v);
        let reach = self.reach(v, known);
        let seen = if flag == OPEN {
        list
        list = self.open(list);
        list = self.put(list, p, known);
        match from <= r.prefix {
        match kind {
        match self.kind(v) {
        match x.as_imm() {
        match z < EXACT {
        p.done.insert(v, done);
        p.met = (p.met.0.max(reach), p.met.1 | v.flags());
        p: &Puts,
        seen: &mut crate::hash::Set<Val>,
        self.added
        self.added += 1;
        self.added == 0
        self.binders.get(&m.aux(x)) == Some(&m.binder_of(x))
        self.dom |= flag;
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.walk(1);
        self.meter.walk(1);
        self.meter.walk(1);
        self.of.insert(level, to);
        self.range |= to.flags();
        self.sp = mark;
        use Kind::*;
        v: Val,
        while self.kind_of(list) == Some(Kind::Link) && !known.0.contains_key(&list) {
        while self.kind_of(list) == Some(Kind::Link) && !p.done.contains_key(&list) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        };
        };
    ) -> bool {
    /// (A list may hold another variable of that level, which nothing reads.)
    /// `x` is the variable itself, for which nothing is put yet.
    /// A dimension that is not free in `v`, or is `z`; from `EXACT` on it is greater than all others.
    /// goes nowhere, and not as a place at which a blank stands.
    /// no value in `done` names a term variable from this level on, or a dimension beyond these flags
    /// Of a variable of any class: its level, and the flag that it gives.
    /// of the term variables among these
    /// the flags of the values that it may change, and of what it puts
    /// the least term variable for which it puts something
    /// The term that stands under `from` variables, under `r.dst` others: `r` says where each level goes. None: it names a level that
    /// Whether one of the variables for which `p` puts something stands in the value, as it is spelled with its solved blanks filled in.
    added: usize,
    binders: Map<u32, u32>,
    dom: u64,
    done: Map<Val, Val>,
    fn fresh_beside(&mut self, v: Val, z: Atom) -> Atom {
    fn is_for(&self, m: &Machine, x: Val) -> bool {
    fn level_of(&self, x: Val) -> (u32, u64) {
    fn put_anew(&mut self, v: Val, hit: u64, p: &mut Puts, known: &mut Reach) -> Val {
    fn put_in_list(&mut self, mut list: Val, p: &mut Puts, known: &mut Reach) -> Val {
    least: u32,
    met: (u32, u64),
    of: Map<u32, Val>,
    pub fn add(&mut self, m: &Machine, x: Val, to: Val) {
    pub fn is_empty(&self) -> bool {
    pub fn len(&self) -> usize {
    pub fn names_one_of(
    pub fn put(&mut self, v: Val, p: &mut Puts, known: &mut Reach) -> Val {
    pub fn reach(&mut self, v: Val, known: &mut Reach) -> u32 {
    pub fn relocate(&mut self, t: Tm, from: u32, r: &Ren, done: &mut Exact<2>) -> Option<Tm> {
    range: u64,
    }
    }
    }
    }
    }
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
//! Values for variables of any class, all at once, put into a value. A variable that stays keeps its type, but for its dimensions.
/// For each value met, a level that is above all term variables in it.
/// What is put for which level, and what has been made of the values met so far.
impl Puts {
impl<'h> Machine<'h> {
pub struct Puts {
pub struct Reach(Map<Val, u32>);
use crate::hash::Map;
use crate::machine::{Exact, Machine};
use crate::read::Ren;
use crate::term::{BlankId, Tm};
use crate::value::*;
}
}
}
