































                        choices.iter().for_each(|c| _ = chosen.seen.remove(c));
                        let mut chosen = clause.clone();
                        self.meter.tick(chosen.seen.len() as u64);
                        self.split([&choices[..], &[d]].concat(), chosen, held, out);
                    _ => {
                    _ if !met.insert(d) => {}
                    clause.symbols.push(p);
                    Cof::Or(a, b) => open.extend([b, a]),
                    first
                    self.reads.note(Read::Bound, p.0);
                    self.true_in(b, clause, known)
                    }
                && seen.insert(c)
                (a, b)
                (b, a)
                (Kind::CofAnd, a, b) => Cof::And(a, b),
                (Kind::CofEq, r, s) => Cof::Eq(r, s),
                (Kind::CofOr, a, b) => Cof::Or(a, b),
                _ => return Some(self.subst_atom(c, s) == Val::TOP),
                _ => self.cof_eq(Val::dim(y), to),
                _ => unreachable!("a cofibration"),
                _ if !clause.seen.insert(c) => {}
                any = self.cof_or(any, clause);
                clause.symbols.iter().any(|&q| self.g.entails(q, p))
                Cof::And(a, b) => work.extend([b, a]),
                Cof::And(a, b) | Cof::Or(a, b) => (a, b),
                Cof::Eq(r, s) if clause.equate(r, s) => {}
                Cof::Eq(r, to) => return Some(self.subst_atom(r, s) == self.subst_atom(to, s)),
                Cof::Known(false) | Cof::Eq(..) => return,
                Cof::Known(true) => {}
                Cof::Or(..) => choices.push(c),
                Cof::Sym(p) => {
                Cof::Var(x) => clause.send(x, Val::TOP),
                continue;
                dom: u64::from(self.aux(word)) << 6,
                it
                known.insert(c, it);
                let clause = self.clause(s);
                let decided = first == (self.kind(c) == Kind::CofOr);
                let first = self.true_in(a, clause, known);
                let it = if decided {
                match self.cof_view(d) {
                return Some(kind == Kind::CofOr);
                return Val::TOP;
                self.kind_of(v),
                self.meter.tick(clause.symbols.len() as u64 / 16);
                Some(Kind::CofEq | Kind::CofAnd | Kind::CofOr)
                Val::TOP => Val::imm(Imm::CofVar, y),
                word,
                work.extend([a, b]);
                }
                }
                } else {
                };
            (_, Val::BOT) | (Val::TOP, _) => b,
            (_, Val::TOP) | (Val::BOT, _) => b,
            (None, None) => Val::BOT,
            (r, s)
            (s, r)
            (symbols.iter()).for_each(|p| self.reads.note(Read::Rank, p.0));
            (Val::BOT, _) | (_, Val::TOP) => a,
            (Val::TOP, _) | (_, Val::BOT) => a,
            ),
            *left = left.checked_sub(1)?;
            // (with no variable sent to a variable the map is searched by halves and only moved)
            0
            0 => Held::NONE,
            4 * self.formers(c)
            _ => Held((self.part(s.word, 0).0 >> 1) as u32),
            _ => match (self.kind(c), self.part(c, 0), self.part(c, 1)) {
            _ => self.mk(Kind::CofAnd, 0, [a, b]),
            _ => self.mk(Kind::CofEq, 0, [s, r]),
            _ => self.mk(Kind::CofOr, 0, [a, b]),
            _ => Subst {
            _ if a == b => a,
            _ if a == b => a,
            _ if known.contains_key(&c) => known[&c],
            _ if r == s => Val::TOP,
            _ if r.payload() < s.payload() => self.mk(Kind::CofEq, 0, [r, s]),
            _ if s == Subst::ID => return v,
            all
            all = self.cof_and(all, atom);
            all.retain(|&s| met.insert((Vec::from_iter(self.entries(s)), self.held_by(s))));
            c = far;
            class.for_each(|e| e.1 = to);
            Cof::And(a, b) | Cof::Or(a, b) => {
            Cof::Eq(r, s) => clause.dim(r) == clause.dim(s),
            Cof::Known(it) => it,
            Cof::Sym(p) => {
            Cof::Var(x) => clause.image(x).is_some(),
            dom: all.get(2 * k + 1).0 >> 1,
            Err(at) => self.map.insert(at, (x, to)),
            if let Cof::And(a, b) | Cof::Or(a, b) = self.cof_view(c)
            if self.entries(s).all(|(y, to)| y != x && to != Val::dim(x)) {
            if self.read_under(near, s, left)? == (kind == Kind::CofOr) {
            if self.true_in(c, &clause, &mut Map::default()) {
            let (a, b) = match self.cof_view(c) {
            let (mut all, mut met) = (Vec::new(), Set::default());
            let (mut open, mut met) = (vec![c], Set::default());
            let (near, far) = if self.kind_of(a) == Some(kind) {
            let all = self.mk_tuple(all.iter().flat_map(|s| [s.word, Val::nat(s.dom)]));
            let atom = match to {
            let atoms = self.entries(s).count();
            let by = if clause.linked { 1 } else { 64 };
            let class = self.map.iter_mut().filter(|e| e.1 == from);
            let kind = self.kind(c);
            limit(Limit::Rows)
            match self.cof_view(c) {
            None => matches!(
            None => v.atom(),
            Ok(at) => assert!(self.map[at].1 == to),
            return holds;
            return r == s;
            return Subst::ID;
            return;
            Run::EMPTY
            self.cof_or(a, b)
            self.conv.clauses.put(c, c, all);
            self.meter.many(if k < 16 { atoms } else { 16 + atoms });
            self.meter.tick((k >= 16).into());
            self.meter.tick(1 + clause.map.len() as u64 / by);
            self.parts(s.word).from(1)
            self.split(vec![c], Clause::default(), 0, &mut all);
            self.tick();
            self.tick();
            Some((imm, _)) => matches!(imm, Imm::Top | Imm::Bot | Imm::CofVar | Imm::Symbol),
            Some((Imm::CofVar, x)) => Cof::Var(x),
            Some((Imm::CofVar, x)) => Some(x),
            Some((Imm::Symbol, p)) => Cof::Sym(SymId(p)),
            Some((Imm::Symbol, p)) if self.symbol_holds(self.held_by(s), SymId(p)) => {
            Some((Imm::Top | Imm::Bot, _)) => Cof::Known(c == Val::TOP),
            Some(_) => None,
            Val::NONE => Subst::ID,
            while let Some(d) = open.pop() {
            word: all.get(2 * k),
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
            } else {
            },
            },
            };
            };
            };
        (0..all.len() / 2).map(move |k| Subst {
        (0..run.len() / 2).map(move |k| ((run.get(2 * k).0 >> 1) as Atom, run.get(2 * k + 1)))
        (seen.len() as u64).min(1 << 29)
        (symbols.into_iter()).fold(all, |all, p| self.cof_and(all, Val::imm(Imm::Symbol, p.0)))
        // (in an order that does not turn on when they were declared)
        a == b || self.clauses(a).all(|s| self.holds_under(b, s))
        all.fold(Val::BOT, |a, (k, b)| {
        any
        assert!(image.tag() == Tag::Dim);
        assert!(image.tag() == v.tag(), "one number, one class");
        at.ok().map(|at| self.map[at].1)
        dom: 0,
        for (k, s) in self.clauses(c).enumerate() {
        for (y, to) in self.entries(s) {
        if dom == 0 {
        if held > MOST || out.len() > MOST / 4 {
        if let Some(holds) = self.read_under(c, s, &mut left) {
        if self.linked {
        if symbols.len() > 1 {
        image
        image
        let (mut seen, mut work) = (Set::default(), vec![c]);
        let (r, s) = (self.dim(r), self.dim(s));
        let (to, from) = if r.payload() < s.payload() {
        let all = cofs.into_iter().enumerate();
        let all = self.parts(known);
        let at = self.map.binary_search_by_key(&x, |e| e.0);
        let at = x.and_then(|x| pairs.binary_search_by_key(&key(x), |e| e[0].get()).ok());
        let dom = map.clone().fold(sym, |dom, e| dom | atom_bit(e.0));
        let held = (self.g).assume_all(&mut self.terms.build(&mut self.pen), clause.symbols);
        let held = held + work.len() + clause.map.len() + clause.symbols.len() + clause.seen.len();
        let image = at.map_or(v, |at| Val(pairs[at][1].get()));
        let image = r.atom().and_then(|x| self.image(x)).unwrap_or(r);
        let key = |x: Atom| Val::nat(x.into()).0;
        let known = self.conv.clauses.get(c, c).unwrap_or_else(|| {
        let known = self.conv.clauses.get(c, Val::STAR);
        let map = map.iter().filter(|&&(x, to)| to != Val::dim(x));
        let most = if known.is_none() {
        let mut all = Val::TOP;
        let mut any = Val::BOT;
        let mut choices = Vec::new();
        let mut left = known.map_or(256, |most| (most.0 >> 1) as u32);
        let mut symbols = Vec::from_iter(self.g.greatest(self.held_by(s)));
        let pairs = map.flat_map(|&(x, to)| [Val::nat(x.into()), to]);
        let pairs = self.parts(s.word).0[1..].as_chunks::<2>().0;
        let parts = [Val::nat(held.0.into())].into_iter().chain(pairs);
        let run = if s == Subst::ID {
        let Some(x) = from.atom().filter(|_| r != s) else {
        let sym = if held == Held::NONE { 0 } else { SYM };
        let word = self.mk(Kind::Subst, (dom >> 6) as u32, parts);
        let x = match v.as_imm() {
        loop {
        map.sort_unstable_by_key(|e| e.0);
        match (a, b) {
        match (a, b) {
        match (r.atom(), s.atom()) {
        match c.as_imm() {
        match s.dom & SYM {
        match self.cof_view(c) {
        match self.map.binary_search_by_key(&x, |e| e.0) {
        match v.as_imm() {
        match word {
        out.push(self.substitution(&mut clause.map, held));
        self.conv.clauses.put(c, Val::STAR, Val::nat(most));
        self.entails(a, b) && self.entails(b, a)
        self.linked |= to.atom().is_some();
        self.meter.many(all.len() / 2);
        self.meter.many(symbols.len());
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(64 * clause.symbols.len() as u64);
        self.send(x, to);
        self.subst(c, s) == Val::TOP
        self.tick();
        Subst { word, dom }
        symbols.sort_by_key(|&p| (self.g.symbol(p).rank, self.g.outer(ItemId(p.0))));
        true
        while let Some(c) = choices.pop() {
        while let Some(c) = work.pop() {
        while let Some(c) = work.pop() {
        word: Val::NONE,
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
        })
        })
        });
        };
        };
        };
        };
        };
    /// A dimension, or a cofibration whose parts have nothing more to substitute into.
    /// after one that took four times as many formers as there are, go by substitution, which remembers shared parts.
    /// choices before this one hold.
    /// False if the clause has become inconsistent.
    /// in the order of the variables
    /// some variable goes to a variable
    /// The conjunction that a solution solves.
    /// the flags of the values that it may change
    /// The most general solutions of the consistent clauses: a judgment holds under `c` when it holds under each.
    /// The solutions of `clause` ∧ ⋀ `work`. A disjunction that holds already is not split. `held`: what the
    /// Whether `s` makes the cofibration ⊤. It is read as a tree, with nothing made; the first long reading, and all
    /// ∀x.φ: the clauses in which x does not occur (theory-universe.md, 16.2).
    And(Val, Val),
    Eq(Val, Val),
    fn cof_view(&self, c: Val) -> Cof {
    fn dim(&self, r: Val) -> Val {
    fn equate(&mut self, r: Val, s: Val) -> bool {
    fn formers(&mut self, c: Val) -> u64 {
    fn image(&self, x: Atom) -> Option<Val> {
    fn read_under(&mut self, mut c: Val, s: Subst, left: &mut u32) -> Option<bool> {
    fn send(&mut self, x: Atom, to: Val) {
    fn split(&mut self, mut work: Vec<Val>, mut clause: Clause, held: usize, out: &mut Vec<Subst>) {
    fn true_in(&mut self, c: Val, clause: &Clause, known: &mut Map<Val, bool>) -> bool {
    Known(bool),
    linked: bool,
    map: Vec<(Atom, Val)>,
    Or(Val, Val),
    pub const ID: Subst = Subst {
    pub fn clauses(&mut self, c: Val) -> impl ExactSizeIterator<Item = Subst> + use<'h> {
    pub fn cof_and(&mut self, a: Val, b: Val) -> Val {
    pub fn cof_any(&mut self, cofs: impl IntoIterator<Item = Val>) -> Val {
    pub fn cof_eq(&mut self, r: Val, s: Val) -> Val {
    pub fn cof_or(&mut self, a: Val, b: Val) -> Val {
    pub fn entails(&mut self, a: Val, b: Val) -> bool {
    pub fn equivalent(&mut self, a: Val, b: Val) -> bool {
    pub fn is_cof(&self, v: Val) -> bool {
    pub(crate) dom: u64,
    pub(crate) fn clause(&mut self, s: Subst) -> Val {
    pub(crate) fn entries(&self, s: Subst) -> impl DoubleEndedIterator<Item = (Atom, Val)> + 'h {
    pub(crate) fn for_all(&mut self, x: Atom, c: Val) -> Val {
    pub(crate) fn held_by(&self, s: Subst) -> Held {
    pub(crate) fn holds_under(&mut self, c: Val, s: Subst) -> bool {
    pub(crate) fn subst_atom(&mut self, v: Val, s: Subst) -> Val {
    pub(crate) fn subst_of(&self, word: Val) -> Subst {
    pub(crate) fn substitution(&mut self, map: &mut [(Atom, Val)], held: Held) -> Subst {
    pub(crate) word: Val,
    seen: Set<Val>,
    Sym(SymId),
    symbols: Vec<SymId>,
    Var(Atom),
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
    };
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cofibrations. Nothing is ever assumed: a hypothesis is split into clauses, and the solution of each is substituted
//! into what is in hand. So a cofibration holds exactly when it is `TOP`.
/// A conjunction of atoms, solved: each class of dimensions goes to its endpoint or to its least variable.
/// Dimensions for dimension variables, ⊤ for cofibration variables, and more symbols that hold.
/// How many atoms the clauses under way may hold; a quarter of it, how many clauses there may be.
/// The object is [symbols, (variable, image)…], in the order of the variables.
const MOST: usize = 1 << 22;
enum Cof {
impl Clause {
impl Subst {
impl<'h> Machine<'h> {
pub struct Subst {
struct Clause {
use crate::globals::{ItemId, SymId};
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::reads::Read;
use crate::value::*;
}
}
}
}
}
}
