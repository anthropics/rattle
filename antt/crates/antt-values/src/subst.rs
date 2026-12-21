// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Substitution into values. Every rule that it can make fire is asked again.

use crate::blank::Open;
use crate::cof::{Subst, WRITTEN};
use crate::globals::{ConId, DefId};
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::scope::{Scope, TYPED};
use crate::term::{self, BlankId, Name, Tm};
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
    pub fn compose(&mut self, a: Subst, b: Subst) -> Subst {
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
    pub fn greatest_atom(&mut self, v: Val) -> Atom {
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
        let greatest = match self.kind(v) {
            Kind::DimClo if z >= EXACT => self.greatest_atom(parts.get(1)).max(z - 1),
            Kind::Link => {
                (self.last_of(v).into_iter()).fold(0, |x, p| x.max(self.greatest_atom(p)))
            }
            _ => parts.iter().fold(0, |x, p| x.max(self.greatest_atom(p))),
        };
        self.conv.atoms.put(v, v, Val::nat(greatest.into()));
        greatest
    }

    /// The dimension and cofibration variables that are free in it.
    pub fn atoms_in(&mut self, v: Val) -> Vec<Val> {
        let (mut work, mut seen, mut found) = (vec![(v, Vec::new())], Set::default(), Vec::new());
        while let Some((v, mut bound)) = work.pop() {
            if v.flags() & ATOMS == 0 || !seen.insert((v, bound.last().copied())) {
                continue;
            }
            self.tick();
            if v.tag() <= Tag::Dim {
                let x = v.as_imm().map(|imm| imm.1).or_else(|| v.atom());
                found.extend(x.filter(|x| !bound.contains(x)).map(|_| v));
                continue;
            }
            if self.kind(v) == Kind::DimClo {
                bound.push(self.aux(v));
            }
            work.extend(self.parts(v).iter().map(|p| (p, bound.clone())));
        }
        found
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
        let least = match self.kind(v) {
            Kind::DimClo => EXACT,
            Kind::Link => {
                (self.last_of(v).into_iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p)))
            }
            _ => (self.parts(v).iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p))),
        };
        self.conv.atoms.put(v, Val::TOP, Val::nat(least.into()));
        least
    }

    /// A variable that is not free in `v`, and a function of `v`. From `EXACT` on it is greater than all that are.
    pub fn fresh_for(&mut self, v: Val) -> Atom {
        match (v.flags() >> 6).trailing_ones() {
            free @ ..EXACT => free,
            _ => self
                .greatest_atom(v)
                .checked_add(1)
                .unwrap_or_else(|| limit(Limit::Ids)),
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
        if s.dom & flags == 0 {
            return Subst::ID;
        }
        // (a long one is not written again for each value)
        if s.dom & !flags == 0 || self.header(s.word).len() > 64 {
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
    pub fn dim_clo(&mut self, z: Atom, v: Val, s: Subst) -> Val {
        let flags = v.flags() & !if z <= EXACT { atom_bit(z) } else { 0 };
        if v.flags() & atom_bit(z) == 0 && v.tag() != Tag::Dim && !self.is_cof(v) {
            let v = self.subst(v, s);
            return self.mk(Kind::Delay, CONSTANT, [v]);
        }
        let greatest = if z < EXACT {
            self.greatest_atom(v)
        } else {
            z - 1
        };
        let s = self.restrict(s, v, flags, greatest);
        self.pending(Kind::DimClo, z, v, flags, s)
    }

    /// Applying it only substitutes.
    pub(crate) fn is_line_of_values(&self, f: Val) -> bool {
        let kind = self.kind(f);
        kind == Kind::DimClo || kind == Kind::Delay && self.part(f, 0).tag() != Tag::Cell
    }

    pub(crate) fn inst_dim_clo(&mut self, clo: Val, r: Val) -> Val {
        let (z, v, s) = (
            self.aux(clo),
            self.part(clo, 0),
            self.subst_of(self.part(clo, 1)),
        );
        if v.tag() == Tag::Dim {
            return if v == Val::dim(z) {
                r
            } else {
                self.subst_atom(v, s)
            };
        }
        let s = match s {
            Subst::ID => self.substitution(&mut [(z, r)], Held::NONE),
            _ => {
                let mut map = Vec::from_iter(self.entries(s).filter(|e| e.0 != z).chain([(z, r)]));
                self.substitution(&mut map, self.held_by(s))
            }
        };
        self.subst(v, s)
    }

    /// A `Moved` cell's value.
    #[inline(never)]
    pub(crate) fn carry_out(&mut self, cell: Val) -> Val {
        let s = self.subst_of(self.part(cell, 1));
        self.rebuild(self.part(cell, 0), s, &mut { AT_ONCE })
    }

    #[inline]
    fn moved(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
        let seen = v.flags() & s.dom != 0;
        if seen { self.moved_slow(v, s, fuel) } else { v }
    }

    fn moved_slow(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
        if v.tag() <= Tag::Dim {
            return self.subst_atom(v, s);
        }
        let greatest = self.greatest_atom(v);
        let s = self.restrict(s, v, v.flags(), greatest);
        if s == Subst::ID {
            return v;
        }
        let cell = self.pending(Kind::Moved, 0, v, v.flags(), s);
        if self.cell(cell) != Val::NONE {
            return self.cell(cell);
        }
        // (a line of dimensions is applied at sight, and puts the substitution off by itself; a variable stays one)
        if *fuel == 0
            && !self.is_cof(v)
            && self.as_written(v).is_none()
            && !matches!(self.kind(v), Kind::DimClo | Kind::Link | Kind::Var)
        {
            return cell;
        }
        *fuel = fuel.saturating_sub(1);
        let done = self.rebuild(v, s, fuel);
