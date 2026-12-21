







































                            return false;
                        choices.iter().for_each(|c| _ = chosen.seen.remove(c));
                        if !self.split([&choices[..], &[d]].concat(), chosen, held, goal, out) {
                        let mut chosen = clause.clone();
                        self.meter.tick(chosen.seen.len() as u64);
                        }
                    _ => {
                    _ if !met.insert(d) => {}
                    clause.symbols.push(p);
                    Cof::Or(a, b) => open.extend([b, a]),
                    first
                    limit(Limit::Rows)
                    self.is_assumed(p);
                    self.true_in(b, clause, known)
                    }
                (Kind::CofAnd, a, b) => Cof::And(a, b),
                (Kind::CofEq, r, s) => Cof::Eq(r, s),
                (Kind::CofOr, a, b) => Cof::Or(a, b),
                .all(|&y| self.true_in(y, &clause, &mut Map::default()))
                .iter()
                _ => self.cof_eq(Val::dim(y), to),
                _ => unreachable!("a cofibration"),
                _ if !clause.seen.insert(c) => {}
                _ if rest.is_empty() => true,
                all.push(s);
                any = self.cof_or(any, clause);
                Cof::And(a, b) => work.extend([b, a]),
                Cof::Eq(r, s) if clause.equate(self, r, s) => {}
                Cof::Known(false) | Cof::Eq(..) => return true,
                Cof::Known(true) => {}
                Cof::Or(..) => choices.push(c),
                Cof::Sym(p) => {
                Cof::Var(x) => clause.send(x, Val::TOP),
                continue;
                dom: u64::from(self.aux(word)) << 6,
                if all.len() > MOST / 4 {
                it
                known.insert(c, it);
                let clause = self.clause(s);
                let decided = first == (self.kind(c) == Kind::CofOr);
                let first = self.true_in(a, clause, known);
                let it = if decided {
                match self.cof_view(d) {
                None => return all,
                None => self.split(vec![x], Clause::default(), 0, &rest, &mut |_, _| false),
                return true;
                return Val::TOP;
                self.kind_of(v),
                Some(_) => self.clauses(x).all(|s| holds(self, s)),
                Some(it) => all.push(it),
                Some(it) if self.kind_of(it) == Some(kind) => work.extend(self.parts(it).iter()),
                Some(Kind::CofEq | Kind::CofAnd | Kind::CofOr)
                true
                Val::TOP => Val::imm(Imm::CofVar, y),
                word,
                work.extend(self.parts(c).iter());
                }
                }
                }
                } else {
                };
            (1, Val::TOP, it) | (1, it, Val::TOP) | (2, Val::BOT, it) | (2, it, Val::BOT) => it,
            (1.., Val::TOP | Val::BOT, _) | (1.., _, Val::TOP | Val::BOT) => whole,
            (_, Val::BOT) | (Val::TOP, _) => b,
            (_, Val::TOP) | (Val::BOT, _) => b,
            (None, None) => Val::BOT,
            (Val::BOT, _) | (_, Val::TOP) => a,
            (Val::TOP, _) | (_, Val::BOT) => a,
            ),
            0 => Held::NONE,
            3 => (3, [Val(self.part(v, 2).0 >> 1); 2]),
            _ => Held((self.part(s.word, 0).0 >> 1) as u32),
            _ => match (self.kind(c), self.part(c, 0), self.part(c, 1)) {
            _ => return whole,
            _ => self.mk(Kind::CofAnd, 0, [a, b]),
            _ => self.mk(Kind::CofEq, 0, [s, r]),
            _ => self.mk(Kind::CofOr, 0, [a, b]),
            _ => self.subst_atom(Val::dim(x), inner) == self.subst_atom(to, inner),
            _ => self.written_cof([whole, Val::nat(form), a, b]),
            _ => Subst {
            _ if a == b => a,
            _ if a == b => a,
            _ if known.contains_key(&c) => known[&c],
            _ if r == s => Val::TOP,
            _ if s == Subst::ID => return v,
            _ if self.comes_first(r, s) => self.mk(Kind::CofEq, 0, [r, s]),
            all
            all = self.cof_and(all, atom);
            all.retain(|&s| met.insert((Vec::from_iter(self.entries(s)), self.held_by(s))));
            c = self.cell(c);
            choices.sort_by_cached_key(|&c| !self.atoms_of(&[c]).is_disjoint(&near));
            class.for_each(|e| e.1 = to);
            Cof::And(a, b) | Cof::Or(a, b) => {
            Cof::Eq(r, s) => clause.dim(r) == clause.dim(s),
            Cof::Known(it) => it,
            Cof::Sym(p) => clause.symbols.iter().any(|&q| self.symbol_entails(q, p)),
            Cof::Var(x) => clause.image(x).is_some(),
            dom: all.get(2 * k + 1).0 >> 1,
            form => (form, [self.part(v, 2), self.part(v, 3)]),
            if all.insert(c) && c.tag() == Tag::Obj {
            if goal
            if self.entries(s).all(|(y, to)| y != x && to != Val::dim(x)) {
            if self.true_in(c, &clause, &mut Map::default()) {
            let (mut all, mut met) = (Vec::new(), Set::default());
            let (mut open, mut met) = (vec![c], Set::default());
            let all = self.mk_tuple(all.iter().flat_map(|s| [s.word, Val::nat(s.dom)]));
            let atom = match to {
            let by = if clause.linked { 1 } else { 64 };
            let class = self.map.iter_mut().filter(|e| e.1 == from);
            let given = self.spread(x, Kind::CofAnd);
            let holds = |m: &mut Self, s| rest.iter().all(|&y| m.subst(y, s) == Val::TOP);
            let near = self.atoms_of(goal);
            let open = |(y, ways): &(&Val, &Vec<Val>)| !given.contains(y) && !ways.contains(&x);
            let rest = Vec::from_iter(wanted.iter().zip(&ways).filter(open).map(|it| *it.0));
            limit(Limit::Rows)
            match self.cof_view(c) {
            match self.conv.clauses.get(x, x) {
            match work.pop() {
            Node::And(a, b) => (1, self.later(env, a), self.later(env, b)),
            Node::Eq(a, b) => (0, self.atomic(env, a), self.atomic(env, b)),
            Node::Or(a, b) => (2, self.later(env, a), self.later(env, b)),
            Node::Sym(p) if whole == Val::TOP => return self.holds_as(Val::imm(Imm::Symbol, p.0)),
            None => matches!(
            None => v.atom(),
            return r == s;
            return Subst::ID;
            return true;
            return true;
            Run::EMPTY
            self.cof_and(x, y)
            self.cof_or(x, y)
            self.conv.clauses.put(c, c, all);
            self.map.insert(at, (x, to));
            self.meter.tick(1 + clause.map.len() as u64 / by);
            self.parts(s.word).from(1)
            self.split(vec![c], Clause::default(), 0, &[], &mut |_, s| {
            self.tick();
            Some((imm, _)) => matches!(imm, Imm::Top | Imm::Bot | Imm::CofVar | Imm::Symbol),
            Some((Imm::CofVar, x)) => Cof::Var(x),
            Some((Imm::CofVar, x)) => Some(x),
            Some((Imm::Symbol, p)) => Cof::Sym(SymId(p)),
            Some((Imm::Symbol, p)) if self.symbol_holds(self.held_by(s), SymId(p)) => {
            Some((Imm::Top | Imm::Bot, _)) => Cof::Known(c == Val::TOP),
            Some(_) => None,
            Val::NONE => Subst::ID,
            Val::TOP => self.subst_atom(Val::cof_var(x), inner) == Val::TOP,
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
            }
            });
            },
            },
            };
        &mut self,
        (0..all.len() / 2).map(move |k| Subst {
        (0..run.len() / 2).map(move |k| ((run.get(2 * k).0 >> 1) as Atom, run.get(2 * k + 1)))
        // (the first that is written is split first)
        // (what is written on both sides is not split)
        all
        all.retain(|c| c.flags() != 0 && c.tag() != Tag::Obj);
        any
        assert!(to.tag() == v.tag() || v.tag() != Tag::Dim && to.tag() != Tag::Dim);
        at.ok().map(|at| self.map[at].1)
        cases.into_iter().rev().all(|x| {
        cell
        choices.reverse();
        cofs.into_iter().fold(Val::BOT, |a, b| self.cof_or(a, b))
        dom: 0,
        for (y, to) in self.entries(s) {
        for _ in 0..128 {
        for s in self.clauses(c) {
        goal: &[Val],
        held: usize,
        if !goal.is_empty() {
        if a == b || b == Val::TOP {
        if dom == 0 {
        if held > MOST {
        if let Err(at) = self.map.binary_search_by_key(&x, |e| e.0) {
        if self.linked {
        is.then(|| match self.part(v, 1).0 >> 1 {
        let (cases, wanted) = (self.spread(a, Kind::CofOr), self.spread(b, Kind::CofAnd));
        let (form, a, b) = match self.terms.node(t) {
        let (mut work, mut all) = (cofs.to_vec(), Set::default());
        let (mut work, mut all) = (vec![whole], Vec::new());
        let (r, s) = (self.dim(r), self.dim(s));
        let (to, from) = if m.comes_first(r, s) { (r, s) } else { (s, r) };
        let [x, y] = [a, b].map(|it| self.force(it));
        let all = self.parts(known);
        let at = self.map.binary_search_by_key(&x, |e| e.0);
        let at = x.and_then(|x| pairs.binary_search_by_key(&key(x), |e| e[0].get()).ok());
        let cell = self.mk(Kind::Put, WRITTEN, parts);
        let dom = map.clone().fold(sym, |dom, e| dom | atom_bit(e.0));
        let held = held + work.len() + clause.map.len() + clause.symbols.len() + clause.seen.len();
        let held = self.held_of(clause.symbols);
        let is = v.tag() == Tag::Cell && self.aux(v) == WRITTEN && self.kind(v) == Kind::Put;
        let key = |x: Atom| Val::nat(x.into()).0;
        let known = self.conv.clauses.get(c, c).unwrap_or_else(|| {
        let map = map.iter().filter(|&&(x, to)| to != Val::dim(x));
        let mut all = Val::TOP;
        let mut any = Val::BOT;
        let mut choices = Vec::new();
        let pairs = map.flat_map(|&(x, to)| [Val::nat(x.into()), to]);
        let pairs = self.parts(s.word).0[1..].as_chunks::<2>().0;
        let parts = [Val::nat(held.0.into())].into_iter().chain(pairs);
        let run = if s == Subst::ID {
        let s = self.substitution(&mut clause.map, held);
        let Some(x) = from.atom().filter(|_| r != s) else {
        let sym = if held == Held::NONE { 0 } else { SYM };
        let symbols = self.greatest(self.held_by(s));
        let to = at.map_or(v, |at| Val(pairs[at][1].get()));
        let ways = Vec::from_iter(wanted.iter().map(|&y| self.spread(y, Kind::CofOr)));
        let whole = if form == 1 {
        let whole = self.atomic(env, t);
        let whole = self.cof_eq(r, s);
        let word = self.mk(Kind::Subst, (dom >> 6) as u32, parts);
        let x = match v.as_imm() {
        map.sort_unstable_by_key(|e| e.0);
        match (a, b) {
        match (a, b) {
        match (form, a, b) {
        match (r.atom(), s.atom()) {
        match c.as_imm() {
        match s.dom & SYM {
        match self.cof_view(c) {
        match v.as_imm() {
        match word {
        mut clause: Clause,
        mut work: Vec<Val>,
        out(self, s)
        out: &mut dyn FnMut(&mut Self, Subst) -> bool,
        r.atom().and_then(|x| self.image(x)).unwrap_or(r)
        self.entails(a, b) && self.entails(b, a)
        self.entries(outer).all(|(x, to)| match to {
        self.linked |= to.atom().is_some();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(64 * clause.symbols.len() as u64);
        self.send(x, to);
        self.set_cell(cell, parts[0]);
        self.so_written(whole, 0, r, s)
        self.so_written(whole, form, a, b)
        self.so_written(whole, form, a, b)
        self.tick();
        self.tick();
        self.written_cof([Val::TOP, Val::nat(3), Val::nat(atom.0), Val::NONE])
        Subst { word, dom }
        symbols.fold(all, |all, p| self.cof_and(all, Val::imm(Imm::Symbol, p.0)))
        to
        true
        vec![whole]
        while c.tag() == Tag::Cell && self.cell(c) != Val::NONE {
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
        }
        }
        } else {
        } else {
        })
        })
        })
        }) && self.includes(self.held_by(inner), self.held_by(outer))
        });
        };
        };
        };
        };
        };
    ) -> bool {
    /// 3 an atom that holds, as a number.
    /// `held`: what the choices before this one hold. False: `out` wants no more. Where all of `goal` holds no solution is wanted.
    /// `r = s`, written so.
    /// A cell for a cofibration, [what it comes to, form, parts…], that keeps how it was written. Forms: 0 =, 1 ∧, 2 ∨,
    /// A dimension, or a cofibration whose parts have nothing more to substitute into.
    /// By ∧ (1) or ∨ (2), written so.
    /// False if the clause has become inconsistent.
    /// in the order of the variables
    /// Its form and parts.
    /// some variable goes to a variable
    /// The clause that `inner` solves entails the one that `outer` solves.
    /// The conjunction that a solution solves.
    /// the flags of the values that it may change
    /// The most general solutions of the consistent clauses: a judgment holds under `c` when it holds under each.
    /// The parts of a conjunction or disjunction; itself, if it has many.
    /// The solutions of `clause` ∧ ⋀ `work`. A disjunction that holds already is not split.
    /// ∀x.φ: the clauses in which x does not occur (theory-universe.md, 16.2).
    And(Val, Val),
    Eq(Val, Val),
    fn atoms_of(&mut self, cofs: &[Val]) -> Set<Val> {
    fn cof_view(&self, mut c: Val) -> Cof {
    fn dim(&self, r: Val) -> Val {
    fn equate(&mut self, m: &Machine, r: Val, s: Val) -> bool {
    fn image(&self, x: Atom) -> Option<Val> {
    fn send(&mut self, x: Atom, to: Val) {
    fn so_written(&mut self, whole: Val, form: u64, a: Val, b: Val) -> Val {
    fn split(
    fn spread(&mut self, whole: Val, kind: Kind) -> Vec<Val> {
    fn true_in(&mut self, c: Val, clause: &Clause, known: &mut Map<Val, bool>) -> bool {
    Known(bool),
    linked: bool,
    map: Vec<(Atom, Val)>,
    Or(Val, Val),
    pub const ID: Subst = Subst {
    pub dom: u64,
    pub fn as_written(&self, v: Val) -> Option<(u64, [Val; 2])> {
    pub fn clause(&mut self, s: Subst) -> Val {
    pub fn clauses(&mut self, c: Val) -> impl ExactSizeIterator<Item = Subst> + use<'h> {
    pub fn cof_and(&mut self, a: Val, b: Val) -> Val {
    pub fn cof_any(&mut self, cofs: impl IntoIterator<Item = Val>) -> Val {
    pub fn cof_eq(&mut self, r: Val, s: Val) -> Val {
    pub fn cof_or(&mut self, a: Val, b: Val) -> Val {
    pub fn connected(&mut self, form: u64, a: Val, b: Val) -> Val {
    pub fn entails(&mut self, a: Val, b: Val) -> bool {
    pub fn entries(&self, s: Subst) -> impl DoubleEndedIterator<Item = (Atom, Val)> + 'h {
    pub fn equation(&mut self, r: Val, s: Val) -> Val {
    pub fn equivalent(&mut self, a: Val, b: Val) -> bool {
    pub fn for_all(&mut self, x: Atom, c: Val) -> Val {
    pub fn held_by(&self, s: Subst) -> Held {
    pub fn is_cof(&self, v: Val) -> bool {
    pub fn lies_within(&mut self, inner: Subst, outer: Subst) -> bool {
    pub fn subst_atom(&mut self, v: Val, s: Subst) -> Val {
    pub fn subst_of(&self, word: Val) -> Subst {
    pub fn substitution(&mut self, map: &mut [(Atom, Val)], held: Held) -> Subst {
    pub word: Val,
    pub(crate) fn cof_as_written(&mut self, env: Env, t: Tm) -> Val {
    pub(crate) fn holds_as(&mut self, atom: Val) -> Val {
    pub(crate) fn written_cof(&mut self, parts: [Val; 4]) -> Val {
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
/// The aux of a `Put` that keeps how a cofibration was written.
/// The object is [symbols, (variable, image)…], in the order of the variables.
const MOST: usize = 1 << 22;
enum Cof {
impl Clause {
impl Subst {
impl<'h> Machine<'h> {
pub struct Subst {
pub(crate) const WRITTEN: u32 = u32::MAX - 1;
struct Clause {
use crate::globals::SymId;
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{Node, Tm};
use crate::value::*;
}
}
}
}
}
}
