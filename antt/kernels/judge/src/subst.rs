


















                    _ => self.moved(parts.get(0), both, &mut 1.max(*fuel)),
                    DimClo => self.dim_clo(aux, parts.get(0), both),
                (_, 0) if reads_symbols => self.subst_lv(Lenv::of(part), s).word(),
                (Elim, 1) => self.moved(part, s, &mut 1.max(*fuel)),
                .as_imm()
                .entries(s)
                .is_some_and(|e| e.0 >= self.least_atom(v));
                .map_or_else(|| v.atom().expect("a variable"), |imm| imm.1);
                .next_back()
                _ => self.moved(part, s, fuel),
                let both = self.compose(self.subst_of(parts.get(1)), s);
                let mut map = Vec::from_iter(self.entries(s).filter(|e| e.0 != z).chain([(z, r)]));
                let own = if reads_symbols { SYM } else { 0 };
                map.push(e);
                r
                return match kind {
                return self.moved(self.cell(v), s, fuel);
                self.make(kind, kind.tag(), aux, own, new.iter())
                self.subst_atom(v, s)
                self.substitution(&mut map, self.held_by(s))
                };
            && !cfg!(antt_plain_way)
            && !self.is_cof(v)
            && (self.entries(s).find(|e| e.0 >= EXACT)).is_some_and(|e| e.0 <= greatest)
            && self
            && v.tag() != Tag::Dim
            // (it stands for its value, which holds wherever it stands and names nothing more)
            _ => (self.greatest_atom(v).checked_add(2)).unwrap_or_else(|| limit(Limit::Ids)) & !1,
            _ => (self.parts(v).iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p))),
            _ => 0,
            _ => parts.iter().fold(0, |x, p| x.max(self.greatest_atom(p))),
            _ => {
            _ => {
            _ => {}
            App | Put => self.apps(p(0), new.from(1).iter()),
            Box => self.mk_box(p(0), p(1), p(2), new.from(3)),
            Clo | Line | Cases | RecTy | Ext | Pi | Thunk => self.terms.flags(Tm(aux)) & term::SYM,
            CofAnd => self.cof_and(p(0), p(1)),
            CofEq => self.cof_eq(p(0), p(1)),
            CofOr => self.cof_or(p(0), p(1)),
            Con => self.con(ConId(aux), new),
            DimClo | Moved if kind == DimClo || !known => {
            Elim => self.mk_frame(Elim, aux, p(0), new.from(1).iter()),
            ElimPart | DataPart | RecordPart | Data | Record | Rigid | Call | Op => self.g.sym(aux),
            ExtApp | OutS | VProj | Cap => self.cube_frame(kind, p(0), new),
            FCoe => self.fcoe(p(0), p(1), p(2), p(3)),
            flags
            flags & !atom_bit(EXACT)
            free @ ..EXACT => free,
            HComType | FHCom | StuckHCom | HCom => self.hcom(p(0), p(1), p(2), p(3), new.from(4)),
            Held::NONE
            if map[..known].binary_search_by_key(&e.0, |d| d.0).is_err() {
            Kind::DimClo => EXACT,
            Kind::DimClo if z >= EXACT => self.greatest_atom(parts.get(1)).max(z - 1),
            let part = match (kind, k) {
            let v = self.subst(v, s);
            PathCon => self.path_con(ConId(aux), Lenv::of(p(0)), new.from(1)),
            PathConPart | PathCon => self.g.sym(self.g.con(ConId(aux)).data.0),
            Proj => self.proj(p(0), Name(aux)),
            Put if aux > 0 => self.proj(p(0), Name(aux - 1)),
            return (known.0 >> 1) as Atom;
            return (known.0 >> 1) as Atom;
            return Atom::MAX;
            return cell;
            return EXACT - 1;
            return if v == Val::dim(z) {
            return s;
            return self.cell(cell);
            return self.greatest_atom(v);
            return self.mk(Kind::Delay, 0, [v]);
            return self.subst_atom(v, s);
            return Subst::ID;
            return v
            return v;
            Rigid | Call | Op => self.call(DefId(aux), Lenv::of(p(0)), new.from(1)),
            self.aux(clo),
            self.greatest_atom(v)
            self.held_by(s)
            self.part(clo, 0),
            self.push(part);
            self.set_cell(done, known);
            self.subst_of(self.part(clo, 1)),
            self.tick();
            StuckCoe | Coe => self.coe(p(0), p(1), p(2), p(3)),
            StuckTCoe | TCoe => self.tcoe(p(0), p(1), p(2), new.from(4), p(3)),
            Subst::ID => self.substitution(&mut [(z, r)], Held::NONE),
            Thunk | Moved | Put if known => {
            V => self.v_type(p(0), p(1), p(2), p(3)),
            v.flags() & s.dom != 0 || cfg!(antt_plain_way) && s.dom != 0 && v.tag() > Tag::Lit;
            Var => self.var(aux as usize, p(0)),
            VIn => self.vin(p(0), p(1), p(2)),
            z - 1
            }
            }
            }
            }
            }
            } else {
            };
            };
        );
        *fuel = fuel.saturating_sub(1);
        // (a line of dimensions is applied at sight, and puts the substitution off by itself)
        // (a long one is not written again for each value)
        // (z is EXACT only if no other variable shares its bit)
        // what has come to a literal, a constructor without fields or a universe is that under any substitution
        done
        done
        for (k, part) in parts.iter().enumerate() {
        for e in self.entries(b) {
        greatest
        if *fuel == 0 && !self.is_cof(v) && self.kind(v) != Kind::DimClo {
        if again && self.cell(done) == Val::NONE && !cfg!(antt_plain_way) {
        if let Some(known) = self.conv.atoms.get(v, v) {
        if let Some(known) = self.conv.atoms.get(v, Val::TOP) {
        if s == Subst::ID {
        if s.dom & !flags == 0 || self.header(s.word).len() > 64 || cfg!(antt_plain_way) {
        if s.dom & flags == 0 && !cfg!(antt_plain_way) {
        if seen { self.moved_slow(v, s, fuel) } else { v }
        if self.cell(cell) != Val::NONE {
        if v.flags() & atom_bit(EXACT) == 0 {
        if v.flags() & atom_bit(EXACT) == 0 {
        if v.flags() & atom_bit(z) == 0
        if v.tag() <= Tag::Dim {
        if v.tag() <= Tag::Dim {
        if v.tag() <= Tag::Dim {
        if v.tag() == Tag::Dim {
        kind == Kind::DimClo || kind == Kind::Delay && self.part(f, 0).tag() != Tag::Cell
        least
        Lenv::new(lv.levels(), held)
        let (first, then) = (self.held_by(a), self.held_by(b));
        let (kind, aux, parts, mark) = (self.kind(v), self.aux(v), self.parts(v), self.sp);
        let (parts, z) = (self.parts(v), self.aux(v));
        let (z, v, s) = (
        let again = atom && done.waits() && self.header(done) == self.header(v);
        let atom = known.tag() <= Tag::Lit && known.flags() == 0 && known != Val::NONE;
        let atoms = (flags & !gone | s.word.flags()) & ATOMS;
        let cell = self.pending(Kind::Moved, 0, v, v.flags(), s);
        let done = match kind {
        let done = self.rebuild(v, s, fuel);
        let flags = if near {
        let flags = v.flags() & !if z <= EXACT { atom_bit(z) } else { 0 };
        let gone = s.dom & ATOMS & !atom_bit(EXACT);
        let greatest = if z < EXACT {
        let greatest = match self.kind(v) {
        let greatest = self.greatest_atom(v);
        let held = if flags & SYM != 0 {
        let held = self.join(first, then);
        let held = self.join(lv.held(), more);
        let kind = self.kind(f);
        let known = if v.waits() { self.cell(v) } else { Val::NONE };
        let known = map.len();
        let known = v.tag() == Tag::Cell && self.cell(v) != Val::NONE && !cfg!(antt_plain_way);
        let least = match self.kind(v) {
        let more = self.held_by(s);
        let mut map = Vec::from_iter(self.entries(a).map(|(x, to)| (x, self.subst_atom(to, b))));
        let mut map = Vec::from_iter(self.entries(s).filter(|e| atom_bit(e.0) & flags != 0));
        let near = s.dom & atom_bit(EXACT) != 0
        let new = self.pushed(mark);
        let p = |k| new.get(k);
        let reads_symbols = match kind {
        let s = match s {
        let s = self.restrict(s, v, flags, greatest);
        let s = self.restrict(s, v, v.flags(), greatest);
        let s = self.subst_of(self.part(cell, 1));
        let seen =
        let variable = self.kind_of(v) == Some(Kind::Var);
        match (v.flags() >> 6).trailing_ones() {
        match kind {
        self.conv.atoms.put(v, v, Val::nat(greatest.into()));
        self.conv.atoms.put(v, Val::TOP, Val::nat(least.into()));
        self.meter.many(parts.len());
        self.meter.many(self.header(v).len());
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.words(parts.len());
        self.moved(v, s, &mut variable.into())
        self.moved(v, s, &mut { AT_ONCE })
        self.pending(Kind::DimClo, z, v, flags, s)
        self.rebuild(self.part(cell, 0), s, &mut { AT_ONCE })
        self.set_cell(cell, done);
        self.sp = mark;
        self.subst(v, s)
        self.substitution(&mut map, held)
        self.substitution(&mut map, held)
        self.tick();
        self.tick();
        self.tick();
        use Kind::*;
        Val(self.mk(kind, aux, [v, s.word]).0 & !ATOMS | atoms)
        {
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
        } != 0;
        } else {
        } else {
        } else {
        };
        };
        };
        };
        };
        };
        };
    #[inline(never)]
    #[inline]
    #[inline]
    /// `v` as a function of `z`, which `fresh_for` gave for all else in `v`; `s` waits for the argument, so that nothing is captured.
    /// A `Moved` cell's value.
    /// A dimension that is not free in `v`, and a function of `v`. From `EXACT` on it is greater than all that are.
    /// An object that stands for a value with these flags under `s`.
    /// Applying it only substitutes.
    /// At least what of `s` the value can see, if it has these flags and this greatest variable.
    /// First `a`, then `b`.
    /// No free variable from `EXACT` on is greater than this.
    /// No free variable from `EXACT` on is less than this.
    /// The same, with nothing run until it is asked for. A variable stays a variable.
    fn compose(&mut self, a: Subst, b: Subst) -> Subst {
    fn least_atom(&mut self, v: Val) -> Atom {
    fn moved(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
    fn moved_slow(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
    fn pending(&mut self, kind: Kind, aux: u32, v: Val, flags: u64, s: Subst) -> Val {
    fn rebuild(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
    fn restrict(&mut self, s: Subst, v: Val, flags: u64, greatest: Atom) -> Subst {
    pub fn subst(&mut self, v: Val, s: Subst) -> Val {
    pub fn subst_later(&mut self, v: Val, s: Subst) -> Val {
    pub fn subst_lv(&mut self, lv: Lenv, s: Subst) -> Lenv {
    pub(crate) fn carry_out(&mut self, cell: Val) -> Val {
    pub(crate) fn dim_clo(&mut self, z: Atom, v: Val, s: Subst) -> Val {
    pub(crate) fn fresh_for(&mut self, v: Val) -> Atom {
    pub(crate) fn greatest_atom(&mut self, v: Val) -> Atom {
    pub(crate) fn inst_dim_clo(&mut self, clo: Val, r: Val) -> Val {
    pub(crate) fn is_line_of_values(&self, f: Val) -> bool {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Substitution into values. Every rule that it can make fire is asked again.
/// How many objects one call goes through before the rest is put off.
const AT_ONCE: u32 = 64;
impl<'h> Machine<'h> {
use crate::cof::Subst;
use crate::globals::{ConId, DefId};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{self, Name, Tm};
use crate::value::*;
}
