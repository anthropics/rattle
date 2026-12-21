// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cofibrations. Nothing is ever assumed: a hypothesis is split into clauses, and the solution of each is substituted
//! into what is in hand. So a cofibration holds exactly when it is `TOP`.

use crate::globals::{ItemId, SymId};
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::reads::Read;
use crate::value::*;

/// Dimensions for dimension variables, ⊤ for cofibration variables, and more symbols that hold.
/// The object is [symbols, (variable, image)…], in the order of the variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Subst {
    pub(crate) word: Val,
    /// the flags of the values that it may change
    pub(crate) dom: u64,
}

impl Subst {
    pub const ID: Subst = Subst {
        word: Val::NONE,
        dom: 0,
    };
}

/// How many atoms the clauses under way may hold; a quarter of it, how many clauses there may be.
const MOST: usize = 1 << 22;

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
        match self.map.binary_search_by_key(&x, |e| e.0) {
            Ok(at) => assert!(self.map[at].1 == to),
            Err(at) => self.map.insert(at, (x, to)),
        }
    }

    fn dim(&self, r: Val) -> Val {
        let image = r.atom().and_then(|x| self.image(x)).unwrap_or(r);
        assert!(image.tag() == Tag::Dim);
        image
    }

    /// False if the clause has become inconsistent.
    fn equate(&mut self, r: Val, s: Val) -> bool {
        let (r, s) = (self.dim(r), self.dim(s));
        let (to, from) = if r.payload() < s.payload() {
            (r, s)
        } else {
            (s, r)
        };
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
    fn cof_view(&self, c: Val) -> Cof {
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
            _ if r.payload() < s.payload() => self.mk(Kind::CofEq, 0, [r, s]),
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

    pub fn cof_any(&mut self, cofs: impl IntoIterator<Item = Val>) -> Val {
        let all = cofs.into_iter().enumerate();
        all.fold(Val::BOT, |a, (k, b)| {
            self.meter.tick((k >= 16).into());
            self.cof_or(a, b)
        })
    }

    pub(crate) fn substitution(&mut self, map: &mut [(Atom, Val)], held: Held) -> Subst {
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

    pub(crate) fn subst_of(&self, word: Val) -> Subst {
        match word {
            Val::NONE => Subst::ID,
            _ => Subst {
                word,
                dom: u64::from(self.aux(word)) << 6,
            },
        }
    }

    pub(crate) fn entries(&self, s: Subst) -> impl DoubleEndedIterator<Item = (Atom, Val)> + 'h {
        let run = if s == Subst::ID {
            Run::EMPTY
        } else {
            self.parts(s.word).from(1)
        };
        (0..run.len() / 2).map(move |k| ((run.get(2 * k).0 >> 1) as Atom, run.get(2 * k + 1)))
    }

    pub(crate) fn held_by(&self, s: Subst) -> Held {
        match s.dom & SYM {
            0 => Held::NONE,
            _ => Held((self.part(s.word, 0).0 >> 1) as u32),
        }
    }

    /// A dimension, or a cofibration whose parts have nothing more to substitute into.
    pub(crate) fn subst_atom(&mut self, v: Val, s: Subst) -> Val {
        let x = match v.as_imm() {
            _ if s == Subst::ID => return v,
            Some((Imm::Symbol, p)) if self.symbol_holds(self.held_by(s), SymId(p)) => {
                return Val::TOP;
            }
            Some((Imm::CofVar, x)) => Some(x),
