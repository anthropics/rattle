





























                                .all(|(p, q)| self.is_like_in(p.1, q.1, places))
                            && (p.into_iter().zip(q))
                            [x, y].map(|it| self.placed(BlankId(self.aux(a)), it.get(0), from));
                        (x.iter().zip(y.iter())).all(|(x, y)| self.is_like_in(x, y, places))
                        *places -= 1;
                        *places -= 1;
                        let [p, q] =
                        let from = self.count(self.common(x.get(0), y.get(0)));
                        p.len() == q.len()
                    _ => false,
                    _ => self.moved(parts.get(0), both, &mut 1.max(*fuel)),
                    DimClo => self.dim_clo(aux, parts.get(0), both),
                    Kind::App | Kind::Proj if *places > 0 => {
                    Kind::Blank if *places > 0 && x.get(1) == y.get(1) => {
                    Kind::Var => [0, self.binder_of(b)].contains(&self.binder_of(a)),
                    let part = self.replace(part, by, dom, done);
                    return like;
                    self.push(part);
                    }
                    }
                && m.kind(x) == Kind::Blank
                && m.peek(x) != x
                (_, 0) if reads_symbols => self.subst_lv(Lenv::of(part), s).word(),
                (App | Call | Rigid | Clo | Line | Thunk | Unmet | Pi | RecTy | Ext | Cases, _)
                (Elim, 1) => self.moved(part, s, &mut 1.max(*fuel)),
                (self.last_of(v).into_iter()).fold(0, |x, p| x.max(self.greatest_atom(p)))
                (self.last_of(v).into_iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p)))
                .as_imm()
                .checked_add(1)
                .entries(s)
                .greatest_atom(v)
                .is_some_and(|e| e.0 >= self.least_atom(v));
                .map_or_else(|| v.atom().expect("a variable"), |imm| imm.1);
                .next_back()
                .unwrap_or_else(|| limit(Limit::Ids)),
                _ => return false,
                _ => self.moved(part, s, fuel),
                bound.push(self.aux(v));
                continue;
                continue;
                false => m.replace(x, by, dom, done),
                for part in self.parts(v).iter() {
                found.extend(x.filter(|x| !bound.contains(x)).map(|_| v));
                if kind != Unmet {
                kept && self.kind(done) == kind && Self::live(new.from(4)).is_none()
                Kind::App | Kind::Proj | Kind::Elim => (a, b) = (self.part(a, 0), self.part(b, 0)),
                Kind::Call => return true,
                let (env, t) = self.enter(like);
                let (x, y) = (self.parts(a), self.parts(b));
                let at = self.subst_scope(self.place_of(v), s);
                let both = self.compose(self.subst_of(parts.get(1)), s);
                let kept = done.waits() && self.parts(done).iter().take(4).eq(new.to(4).iter());
                let like = self.make(kind, kind.tag(), aux, own, new.iter());
                let mark = self.sp;
                let mut map = Vec::from_iter(self.entries(s).filter(|e| e.0 != z).chain([(z, r)]));
                let now = self.eval_cube(env, t);
                let own = v.flags() & META | if self.reads_symbols(v) { SYM } else { 0 };
                let ty = self.replace(self.part(v, 0), by, dom, done);
                let x = v.as_imm().map(|imm| imm.1).or_else(|| v.atom());
                map.push(e);
                match self.kind(a) {
                now
                r
                return false;
                return false;
                return match kind {
                return self.blank(term::BlankId(aux), at);
                return self.map_list(v, (s.dom, true), &mut |m, x| m.moved_argument(x, s, fuel));
                return self.moved(self.cell(v), s, fuel);
                return self.var_of(self.aux(known) as usize, ty, self.binder_of(known));
                self.holds_as(v)
                self.remade(v, self.pushed(mark))
                self.sp = mark;
                self.subst_atom(v, s)
                self.substitution(&mut map, self.held_by(s))
                true => m.replace_in_place(x, by, dom, done),
                | (Put | ProofSort, 1..)
                | (Sub, 3) => self.moved_argument(part, s, fuel),
                }
                }
                }
                };
            && !matches!(self.kind(v), Kind::DimClo | Kind::Link | Kind::Var)
            && !self.is_cof(v)
            && (self.entries(s).find(|e| e.0 >= EXACT)).is_some_and(|e| e.0 <= greatest)
            && self
            && self.as_written(v).is_none()
            // (a solution may hold a list in which the blank is a let's value)
            _ => (self.parts(v).iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p))),
            _ => 0,
            _ => parts.iter().fold(0, |x, p| x.max(self.greatest_atom(p))),
            _ => self
            _ => v.waits() && self.same_call(v, done),
            _ => {
            _ => {
            _ => {
            _ => {}
            _ if kind.is_closure() => self.terms.flags(Tm(aux)) & term::SYM,
            _ if opened != v => self.replace(opened, by, dom, done),
            App | Put => self.apps(p(0), new.from(1).iter()),
            Blank => {
            Box => self.box_of([0, 1, 2, 3].map(p), new.from(4)),
            Coe | HCom => {
            CofAnd => self.cof_and(p(0), p(1)),
            CofEq => self.cof_eq(p(0), p(1)),
            CofOr => self.cof_or(p(0), p(1)),
            Con => self.con(ConId(aux), new),
            DimClo | Moved if kind == DimClo || self.cell(v) == Val::NONE => {
            Elim => self.mk_frame(Elim, aux, p(0), new.from(1).iter()),
            ElimPart | DataPart | RecordPart | Data | Record | Rigid | Call | Op => self.sym(aux),
            ExtApp | OutS | VProj | Cap => self.cube_frame(kind, p(0), new),
            FCoe => self.fcoe(p(0), p(1), p(2), p(3)),
            flags
            flags & !atom_bit(EXACT)
            free @ ..EXACT => free,
            HComType | FHCom | StuckHCom | HCom => self.hcom(p(0), p(1), p(2), p(3), new.from(4)),
            Held::NONE
            if !a.waits() {
            if !b.waits() || self.header(a) != self.header(b) {
            if [v, known].map(Val::tag) == [Tag::Var; 2] && self.part(known, 0) == Val::NONE {
            if map[..known].binary_search_by_key(&e.0, |d| d.0).is_err() {
            if self.kind(v) == Kind::DimClo {
            if v.flags() & ATOMS == 0 || !seen.insert((v, bound.last().copied())) {
            if v.tag() <= Tag::Dim {
            Kind::Blank => self.replace_in_place(v, by, dom, done),
            Kind::DimClo => EXACT,
            Kind::DimClo if z >= EXACT => self.greatest_atom(parts.get(1)).max(z - 1),
            Kind::Link => self.map_list(v, (dom, true), &mut |m, x| match x.stale()
            Kind::Link => {
            Kind::Link => {
            let part = match (kind, k) {
            let v = self.subst(v, s);
            Link => {
            match self.kind(a) {
            new => new,
            PathCon => self.path_con(ConId(aux), Lenv::of(p(0)), new.from(1)),
            PathConPart | PathCon => self.sym(self.con_ref(ConId(aux)).data.0),
            Proj => self.proj(p(0), Name(aux)),
            Put if aux == TYPED => self.typed(p(0), p(1)),
            Put if aux == WRITTEN => self.written_cof([p(0), p(1), p(2), p(3)]),
            Put if aux > 0 => self.proj(p(0), Name(aux - 1)),
            return (known.0 >> 1) as Atom;
            return (known.0 >> 1) as Atom;
            return Atom::MAX;
            return cell;
            return EXACT - 1;
            return if v == Val::dim(z) {
            return known;
            return s;
            return self.cell(cell);
            return self.greatest_atom(v);
            return self.mk(Kind::Delay, CONSTANT, [v]);
            return self.subst_atom(v, s);
            return Subst::ID;
            return v
            return v;
            return v;
            return v;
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
            self.tick();
            StuckCoe | Coe => self.coe(p(0), p(1), p(2), p(3)),
            StuckTCoe | TCoe => self.tcoe(p(0), p(1), p(2), new.from(4), p(3)),
            Subst::ID => self.substitution(&mut [(z, r)], Held::NONE),
            Thunk | Moved | Put if self.cell(v) != Val::NONE && aux < WRITTEN => {
            V => self.v_type(p(0), p(1), p(2), p(3)),
            Val::TOP if self.names_lines && v.tag() == Tag::Imm && v != Val::TOP => {
            Var => self.var_of(aux as usize, p(0), self.binder_of(v)),
            VIn => self.vin_of([0, 1, 2, 3, 4, 5].map(p)),
            work.extend(self.parts(v).iter().map(|p| (p, bound.clone())));
            z - 1
            {
            || a.stuck() && b.stuck() && self.header(a) == self.header(b) && {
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
            }),
            };
            };
        &mut self,
        );
        *fuel = fuel.saturating_sub(1);
        // (a line of dimensions is applied at sight, and puts the substitution off by itself; a variable stays one)
        // (a list may lead back to it through the value of a let, which stays as it is there)
        // (a long one is not written again for each value)
        // (a variable goes by its level)
        // (what is put off may stand under a face)
        // (what waits for a blank stands only in what has one open)
        // what the old one came to is not computed again, if it is a word that holds no other
        0 != match kind {
        a == b
        blank: Val,
        by: &[(Val, Val)],
        dom: u64,
        done
        done
        done.insert(v, new);
        done.insert(v, v);
        done: &mut Map<Val, Val>,
        false
        for (k, part) in parts.iter().enumerate() {
        for _ in 0..8 {
        for e in self.entries(b) {
        found
        greatest
        if *fuel == 0
        if again && bare && self.cell(done) == Val::NONE {
        if dom == META && self.kind(v) != Kind::Link && self.open_in(v) != Open::Terms {
        if let Some(known) = by.iter().find(is).map(|it| it.1).or(done.get(&v).copied()) {
        if let Some(known) = self.conv.atoms.get(v, v) {
        if let Some(known) = self.conv.atoms.get(v, Val::TOP) {
        if s == Subst::ID {
        if s.dom & !flags == 0 || self.header(s.word).len() > 64 {
        if s.dom & flags == 0 {
        if seen { self.moved_slow(v, s, fuel) } else { v }
        if self.cell(cell) != Val::NONE {
        if v.flags() & atom_bit(EXACT) == 0 {
        if v.flags() & atom_bit(EXACT) == 0 {
        if v.flags() & atom_bit(z) == 0 && v.tag() != Tag::Dim && !self.is_cof(v) {
        if v.flags() & dom == 0 || v.tag() <= Tag::Lit {
        if v.tag() <= Tag::Dim {
        if v.tag() <= Tag::Dim {
        if v.tag() <= Tag::Dim {
        if v.tag() == Tag::Dim {
        if v.tag() == Tag::Var && by.iter().all(|it| it.0.tag() != Tag::Var) {
        kind == Kind::DimClo || kind == Kind::Delay && self.part(f, 0).tag() != Tag::Cell
        least
        Lenv::new(lv.levels(), held)
        let (first, then) = (self.held_by(a), self.held_by(b));
        let (kind, aux) = (self.kind(v), self.aux(v));
        let (kind, aux) = (self.kind(v), self.aux(v));
        let (kind, aux, parts, mark) = (self.kind(v), self.aux(v), self.parts(v), self.sp);
        let (mut work, mut seen, mut found) = (vec![(v, Vec::new())], Set::default(), Vec::new());
        let (opened, mark) = (if put_off { v } else { self.open(v) }, self.sp);
        let (parts, z) = (self.parts(v), self.aux(v));
        let (z, v, s) = (
        let again = match kind {
        let at = self.place_of(blank);
        let atoms = (flags & !gone | s.word.flags()) & ATOMS;
        let bare = matches!(known.tag(), Tag::Nat | Tag::Con0) || known.as_universe().is_some();
        let cell = self.pending(Kind::Moved, 0, v, v.flags(), s);
        let dom = by.iter().fold(0, |all, it| all | it.0.flags()) & (OPEN | META);
        let dom = if waits { META } else { dom };
        let done = self.rebuild(v, s, fuel);
        let done = self.remade(v, new);
        let flags = if near {
        let flags = v.flags() & !if z <= EXACT { atom_bit(z) } else { 0 };
        let gone = s.dom & ATOMS & !atom_bit(EXACT);
        let greatest = if z < EXACT {
        let greatest = match self.kind(v) {
        let greatest = self.greatest_atom(v);
        let held = if flags & SYM != 0 {
        let held = self.join(first, then);
        let held = self.join(lv.held(), more);
        let is = |it: &&(Val, Val)| self.is_like(it.0, v);
        let kind = self.kind(f);
        let known = if v.waits() { self.cell(v) } else { Val::NONE };
        let known = map.len();
        let least = match self.kind(v) {
        let list = self.replace(at.list, by, dom, done);
        let more = self.held_by(s);
        let mut map = Vec::from_iter(self.entries(a).map(|(x, to)| (x, self.subst_atom(to, b))));
        let mut map = Vec::from_iter(self.entries(s).filter(|e| atom_bit(e.0) & flags != 0));
        let near = s.dom & atom_bit(EXACT) != 0
        let new = match self.kind(v) {
        let new = self.pushed(mark);
        let p = |k| new.get(k);
        let parts = self.run_of(parts);
        let put_off = v.tag() == Tag::Cell && self.is_put_off(v);
        let reads_symbols = self.reads_symbols(v);
        let s = match s {
        let s = self.restrict(s, v, flags, greatest);
        let s = self.restrict(s, v, v.flags(), greatest);
        let s = self.subst_of(self.part(cell, 1));
        let seen = v.flags() & s.dom != 0;
        let variable = self.kind_of(v) == Some(Kind::Var);
        let waits = by.iter().all(|it| self.blocker(it.0).is_some());
        match (v.flags() >> 6).trailing_ones() {
        match kind {
        match kind {
        match self.moved(v, s, fuel) {
        new
        self.blank(term::BlankId(self.aux(blank)), Scope { list, ..at })
        self.conv.atoms.put(v, v, Val::nat(greatest.into()));
        self.conv.atoms.put(v, Val::TOP, Val::nat(least.into()));
        self.deeper();
        self.is_like_in(a, b, &mut 256)
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.moved(v, s, &mut variable.into())
        self.moved(v, s, &mut { AT_ONCE })
        self.pending(Kind::DimClo, z, v, flags, s)
        self.rebuild(self.part(cell, 0), s, &mut { AT_ONCE })
        self.remade(v, parts)
        self.replace(v, by, dom, &mut Map::default())
        self.set_cell(cell, done);
        self.sp = mark;
        self.sp = mark;
        self.subst(v, s)
        self.substitution(&mut map, held)
        self.substitution(&mut map, held)
        self.tick();
        self.tick();
        self.tick();
        use Kind::*;
        use Kind::*;
        use Kind::*;
        Val(self.mk(kind, aux, [v, s.word]).0 & !ATOMS | atoms)
        while let Some((v, mut bound)) = work.pop() {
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
        } else {
        } else {
        };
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
    #[inline]
    ) -> Val {
    /// `places`: how many places and frames may be gone into.
    /// `v` as a function of `z`, which `fresh_for` gave for all else in `v`; `s` waits for the argument, so that nothing is captured.
    /// A `Moved` cell's value.
    /// A variable that is not free in `v`, and a function of `v`. From `EXACT` on it is greater than all that are.
    /// An object that stands for a value with these flags under `s`.
    /// Applying it only substitutes.
    /// At least what of `s` the value can see, if it has these flags and this greatest variable.
    /// First `a`, then `b`.
    /// No free variable from `EXACT` on is greater than this.
    /// No free variable from `EXACT` on is less than this.
    /// One variable, or one blank at one place, under the same applications and projections, wherever these lie.
    /// The dimension and cofibration variables that are free in it.
    /// The like of `v` with other parts.
    /// The like of an object with these parts.
    /// The same, with nothing run until it is asked for. A variable stays a variable.
    /// The value with the second of each pair in the place of the first, a variable or a stuck value. A new variable with no
    /// Two calls of one definition under a few frames on which no face can act.
    /// type takes the old one's.
    /// What is no face: an atom that comes to hold is still shown.
    fn is_like_in(&self, a: Val, b: Val, places: &mut u32) -> bool {
    fn least_atom(&mut self, v: Val) -> Atom {
    fn moved(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
    fn moved_argument(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
    fn moved_slow(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
    fn pending(&mut self, kind: Kind, aux: u32, v: Val, flags: u64, s: Subst) -> Val {
    fn reads_symbols(&self, v: Val) -> bool {
    fn rebuild(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
    fn replace(&mut self, v: Val, by: &[(Val, Val)], dom: u64, done: &mut Map<Val, Val>) -> Val {
    fn replace_in_place(
    fn restrict(&mut self, s: Subst, v: Val, flags: u64, greatest: Atom) -> Subst {
    fn same_call(&self, mut a: Val, mut b: Val) -> bool {
    pub fn atoms_in(&mut self, v: Val) -> Vec<Val> {
    pub fn compose(&mut self, a: Subst, b: Subst) -> Subst {
    pub fn dim_clo(&mut self, z: Atom, v: Val, s: Subst) -> Val {
    pub fn fresh_for(&mut self, v: Val) -> Atom {
    pub fn greatest_atom(&mut self, v: Val) -> Atom {
    pub fn is_like(&self, a: Val, b: Val) -> bool {
    pub fn replaced(&mut self, v: Val, by: &[(Val, Val)]) -> Val {
    pub fn subst(&mut self, v: Val, s: Subst) -> Val {
    pub fn subst_later(&mut self, v: Val, s: Subst) -> Val {
    pub fn subst_lv(&mut self, lv: Lenv, s: Subst) -> Lenv {
    pub fn with_parts(&mut self, v: Val, parts: &[Val]) -> Val {
    pub(crate) fn carry_out(&mut self, cell: Val) -> Val {
    pub(crate) fn inst_dim_clo(&mut self, clo: Val, r: Val) -> Val {
    pub(crate) fn is_line_of_values(&self, f: Val) -> bool {
    pub(crate) fn remade(&mut self, v: Val, new: Run<'h>) -> Val {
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
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Substitution into values. Every rule that it can make fire is asked again.
/// How many objects one call goes through before the rest is put off.
const AT_ONCE: u32 = 64;
impl<'h> Machine<'h> {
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
}
