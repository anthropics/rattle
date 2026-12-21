// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Substitution into values. Every rule that it can make fire is asked again.

use crate::cof::Subst;
use crate::globals::{ConId, DefId};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{self, Name, Tm};
use crate::value::*;

/// How many objects one call goes through before the rest is put off.
const AT_ONCE: u32 = 64;

impl<'h> Machine<'h> {
    #[inline]
    pub fn subst(&mut self, v: Val, s: Subst) -> Val {
        self.moved(v, s, &mut { AT_ONCE })
    }

    /// The same, with nothing run until it is asked for. A variable stays a variable.
    pub fn subst_later(&mut self, v: Val, s: Subst) -> Val {
        let variable = self.kind_of(v) == Some(Kind::Var);
        self.moved(v, s, &mut variable.into())
    }

    pub fn subst_lv(&mut self, lv: Lenv, s: Subst) -> Lenv {
        let more = self.held_by(s);
        let held = self.join(lv.held(), more);
        Lenv::new(lv.levels(), held)
    }

    /// First `a`, then `b`.
    fn compose(&mut self, a: Subst, b: Subst) -> Subst {
        let mut map = Vec::from_iter(self.entries(a).map(|(x, to)| (x, self.subst_atom(to, b))));
        let known = map.len();
        for e in self.entries(b) {
            self.tick();
            if map[..known].binary_search_by_key(&e.0, |d| d.0).is_err() {
                map.push(e);
            }
        }
        let (first, then) = (self.held_by(a), self.held_by(b));
        let held = self.join(first, then);
        self.substitution(&mut map, held)
    }

    /// No free variable from `EXACT` on is greater than this.
    pub(crate) fn greatest_atom(&mut self, v: Val) -> Atom {
        if v.flags() & atom_bit(EXACT) == 0 {
            return EXACT - 1;
        }
        if v.tag() <= Tag::Dim {
            return v
                .as_imm()
                .map_or_else(|| v.atom().expect("a variable"), |imm| imm.1);
        }
        if let Some(known) = self.conv.atoms.get(v, v) {
            return (known.0 >> 1) as Atom;
        }
        self.meter.probe();
        self.tick();
        let (parts, z) = (self.parts(v), self.aux(v));
        self.meter.many(parts.len());
        let greatest = match self.kind(v) {
            Kind::DimClo if z >= EXACT => self.greatest_atom(parts.get(1)).max(z - 1),
            _ => parts.iter().fold(0, |x, p| x.max(self.greatest_atom(p))),
        };
        self.conv.atoms.put(v, v, Val::nat(greatest.into()));
        greatest
    }

    /// No free variable from `EXACT` on is less than this.
    fn least_atom(&mut self, v: Val) -> Atom {
        if v.flags() & atom_bit(EXACT) == 0 {
            return Atom::MAX;
        }
        if v.tag() <= Tag::Dim {
            return self.greatest_atom(v);
        }
        if let Some(known) = self.conv.atoms.get(v, Val::TOP) {
            return (known.0 >> 1) as Atom;
        }
        self.meter.probe();
        self.tick();
        self.meter.many(self.header(v).len());
        let least = match self.kind(v) {
            Kind::DimClo => EXACT,
            _ => (self.parts(v).iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p))),
        };
        self.conv.atoms.put(v, Val::TOP, Val::nat(least.into()));
        least
    }

    /// A dimension that is not free in `v`, and a function of `v`. From `EXACT` on it is greater than all that are.
    pub(crate) fn fresh_for(&mut self, v: Val) -> Atom {
        match (v.flags() >> 6).trailing_ones() {
            free @ ..EXACT => free,
            _ => (self.greatest_atom(v).checked_add(2)).unwrap_or_else(|| limit(Limit::Ids)) & !1,
        }
    }

    /// At least what of `s` the value can see, if it has these flags and this greatest variable.
    fn restrict(&mut self, s: Subst, v: Val, flags: u64, greatest: Atom) -> Subst {
        let near = s.dom & atom_bit(EXACT) != 0
            && (self.entries(s).find(|e| e.0 >= EXACT)).is_some_and(|e| e.0 <= greatest)
            && self
                .entries(s)
                .next_back()
                .is_some_and(|e| e.0 >= self.least_atom(v));
        let flags = if near {
            flags
        } else {
            flags & !atom_bit(EXACT)
        };
        if s.dom & flags == 0 && !cfg!(antt_plain_way) {
            return Subst::ID;
        }
        // (a long one is not written again for each value)
        if s.dom & !flags == 0 || self.header(s.word).len() > 64 || cfg!(antt_plain_way) {
            return s;
        }
        let mut map = Vec::from_iter(self.entries(s).filter(|e| atom_bit(e.0) & flags != 0));
        let held = if flags & SYM != 0 {
            self.held_by(s)
        } else {
            Held::NONE
        };
        self.substitution(&mut map, held)
    }

    /// An object that stands for a value with these flags under `s`.
    fn pending(&mut self, kind: Kind, aux: u32, v: Val, flags: u64, s: Subst) -> Val {
        let gone = s.dom & ATOMS & !atom_bit(EXACT);
        let atoms = (flags & !gone | s.word.flags()) & ATOMS;
        Val(self.mk(kind, aux, [v, s.word]).0 & !ATOMS | atoms)
    }

    /// `v` as a function of `z`, which `fresh_for` gave for all else in `v`; `s` waits for the argument, so that nothing is captured.
    pub(crate) fn dim_clo(&mut self, z: Atom, v: Val, s: Subst) -> Val {
        // (z is EXACT only if no other variable shares its bit)
        let flags = v.flags() & !if z <= EXACT { atom_bit(z) } else { 0 };
        if v.flags() & atom_bit(z) == 0
            && v.tag() != Tag::Dim
            && !self.is_cof(v)
            && !cfg!(antt_plain_way)
        {
            let v = self.subst(v, s);
