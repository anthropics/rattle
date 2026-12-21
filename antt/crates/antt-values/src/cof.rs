// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cofibrations. Nothing is ever assumed: a hypothesis is split into clauses, and the solution of each is substituted
//! into what is in hand. So a cofibration holds exactly when it is `TOP`.

use crate::globals::SymId;
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{Node, Tm};
use crate::value::*;

/// Dimensions for dimension variables, ⊤ for cofibration variables, and more symbols that hold.
/// The object is [symbols, (variable, image)…], in the order of the variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Subst {
    pub word: Val,
    /// the flags of the values that it may change
    pub dom: u64,
}

impl Subst {
    pub const ID: Subst = Subst {
        word: Val::NONE,
        dom: 0,
    };
}

/// How many atoms the clauses under way may hold; a quarter of it, how many clauses there may be.
const MOST: usize = 1 << 22;

/// The aux of a `Put` that keeps how a cofibration was written.
pub(crate) const WRITTEN: u32 = u32::MAX - 1;

enum Cof {
    Known(bool),
    Var(Atom),
    Sym(SymId),
    Eq(Val, Val),
    And(Val, Val),
    Or(Val, Val),
}

/// A conjunction of atoms, solved: each class of dimensions goes to its endpoint or to its least variable.
#[derive(Clone, Default)]
struct Clause {
    /// in the order of the variables
    map: Vec<(Atom, Val)>,
    /// some variable goes to a variable
    linked: bool,
    symbols: Vec<SymId>,
    seen: Set<Val>,
}

impl Clause {
    fn image(&self, x: Atom) -> Option<Val> {
        let at = self.map.binary_search_by_key(&x, |e| e.0);
        at.ok().map(|at| self.map[at].1)
    }

    fn send(&mut self, x: Atom, to: Val) {
        if let Err(at) = self.map.binary_search_by_key(&x, |e| e.0) {
            self.map.insert(at, (x, to));
        }
    }

    fn dim(&self, r: Val) -> Val {
        r.atom().and_then(|x| self.image(x)).unwrap_or(r)
    }

    /// False if the clause has become inconsistent.
    fn equate(&mut self, m: &Machine, r: Val, s: Val) -> bool {
        let (r, s) = (self.dim(r), self.dim(s));
        let (to, from) = if m.comes_first(r, s) { (r, s) } else { (s, r) };
        let Some(x) = from.atom().filter(|_| r != s) else {
            return r == s;
        };
        if self.linked {
            let class = self.map.iter_mut().filter(|e| e.1 == from);
            class.for_each(|e| e.1 = to);
        }
        self.linked |= to.atom().is_some();
        self.send(x, to);
        true
    }
}

impl<'h> Machine<'h> {
    fn cof_view(&self, mut c: Val) -> Cof {
        while c.tag() == Tag::Cell && self.cell(c) != Val::NONE {
            c = self.cell(c);
        }
        match c.as_imm() {
            Some((Imm::CofVar, x)) => Cof::Var(x),
            Some((Imm::Symbol, p)) => Cof::Sym(SymId(p)),
            Some((Imm::Top | Imm::Bot, _)) => Cof::Known(c == Val::TOP),
            _ => match (self.kind(c), self.part(c, 0), self.part(c, 1)) {
                (Kind::CofEq, r, s) => Cof::Eq(r, s),
                (Kind::CofAnd, a, b) => Cof::And(a, b),
                (Kind::CofOr, a, b) => Cof::Or(a, b),
                _ => unreachable!("a cofibration"),
            },
        }
    }

    pub fn is_cof(&self, v: Val) -> bool {
        match v.as_imm() {
            Some((imm, _)) => matches!(imm, Imm::Top | Imm::Bot | Imm::CofVar | Imm::Symbol),
            None => matches!(
                self.kind_of(v),
                Some(Kind::CofEq | Kind::CofAnd | Kind::CofOr)
            ),
        }
    }

    pub fn cof_eq(&mut self, r: Val, s: Val) -> Val {
        match (r.atom(), s.atom()) {
            _ if r == s => Val::TOP,
            (None, None) => Val::BOT,
            _ if self.comes_first(r, s) => self.mk(Kind::CofEq, 0, [r, s]),
            _ => self.mk(Kind::CofEq, 0, [s, r]),
        }
    }

    pub fn cof_and(&mut self, a: Val, b: Val) -> Val {
        match (a, b) {
            (Val::BOT, _) | (_, Val::TOP) => a,
            (_, Val::BOT) | (Val::TOP, _) => b,
            _ if a == b => a,
            _ => self.mk(Kind::CofAnd, 0, [a, b]),
        }
    }

    pub fn cof_or(&mut self, a: Val, b: Val) -> Val {
        match (a, b) {
            (Val::TOP, _) | (_, Val::BOT) => a,
            (_, Val::TOP) | (Val::BOT, _) => b,
            _ if a == b => a,
            _ => self.mk(Kind::CofOr, 0, [a, b]),
        }
    }

    /// A cell for a cofibration, [what it comes to, form, parts…], that keeps how it was written. Forms: 0 =, 1 ∧, 2 ∨,
    /// 3 an atom that holds, as a number.
    pub(crate) fn written_cof(&mut self, parts: [Val; 4]) -> Val {
        let cell = self.mk(Kind::Put, WRITTEN, parts);
        self.set_cell(cell, parts[0]);
        cell
    }

    /// Its form and parts.
    pub fn as_written(&self, v: Val) -> Option<(u64, [Val; 2])> {
        let is = v.tag() == Tag::Cell && self.aux(v) == WRITTEN && self.kind(v) == Kind::Put;
        is.then(|| match self.part(v, 1).0 >> 1 {
            3 => (3, [Val(self.part(v, 2).0 >> 1); 2]),
            form => (form, [self.part(v, 2), self.part(v, 3)]),
        })
    }

    pub(crate) fn holds_as(&mut self, atom: Val) -> Val {
        self.written_cof([Val::TOP, Val::nat(3), Val::nat(atom.0), Val::NONE])
    }

    pub(crate) fn cof_as_written(&mut self, env: Env, t: Tm) -> Val {
        let whole = self.atomic(env, t);
        let (form, a, b) = match self.terms.node(t) {
            Node::Eq(a, b) => (0, self.atomic(env, a), self.atomic(env, b)),
            Node::And(a, b) => (1, self.later(env, a), self.later(env, b)),
            Node::Or(a, b) => (2, self.later(env, a), self.later(env, b)),
            Node::Sym(p) if whole == Val::TOP => return self.holds_as(Val::imm(Imm::Symbol, p.0)),
            _ => return whole,
        };
        self.so_written(whole, form, a, b)
    }

    /// `r = s`, written so.
    pub fn equation(&mut self, r: Val, s: Val) -> Val {
        let whole = self.cof_eq(r, s);
        self.so_written(whole, 0, r, s)
    }

    /// By ∧ (1) or ∨ (2), written so.
    pub fn connected(&mut self, form: u64, a: Val, b: Val) -> Val {
        let [x, y] = [a, b].map(|it| self.force(it));
        let whole = if form == 1 {
            self.cof_and(x, y)
        } else {
            self.cof_or(x, y)
        };
        self.so_written(whole, form, a, b)
    }

    fn so_written(&mut self, whole: Val, form: u64, a: Val, b: Val) -> Val {
        match (form, a, b) {
            (1, Val::TOP, it) | (1, it, Val::TOP) | (2, Val::BOT, it) | (2, it, Val::BOT) => it,
            (1.., Val::TOP | Val::BOT, _) | (1.., _, Val::TOP | Val::BOT) => whole,
            _ => self.written_cof([whole, Val::nat(form), a, b]),
        }
    }

    pub fn cof_any(&mut self, cofs: impl IntoIterator<Item = Val>) -> Val {
        cofs.into_iter().fold(Val::BOT, |a, b| self.cof_or(a, b))
    }

    pub fn substitution(&mut self, map: &mut [(Atom, Val)], held: Held) -> Subst {
        map.sort_unstable_by_key(|e| e.0);
        let map = map.iter().filter(|&&(x, to)| to != Val::dim(x));
        let sym = if held == Held::NONE { 0 } else { SYM };
        let dom = map.clone().fold(sym, |dom, e| dom | atom_bit(e.0));
        if dom == 0 {
            return Subst::ID;
        }
        let pairs = map.flat_map(|&(x, to)| [Val::nat(x.into()), to]);
        let parts = [Val::nat(held.0.into())].into_iter().chain(pairs);
        let word = self.mk(Kind::Subst, (dom >> 6) as u32, parts);
        Subst { word, dom }
    }

    pub fn subst_of(&self, word: Val) -> Subst {
        match word {
            Val::NONE => Subst::ID,
            _ => Subst {
                word,
                dom: u64::from(self.aux(word)) << 6,
            },
        }
    }

    pub fn entries(&self, s: Subst) -> impl DoubleEndedIterator<Item = (Atom, Val)> + 'h {
        let run = if s == Subst::ID {
            Run::EMPTY
        } else {
