























                    (pad.levels[x.0], pad.depth) = (pad.depth, pad.depth + 1);
                    .expect("a variable of the term was given no value")
                    [self.mk(Node::Eq(it, one)), y],
                    [self.mk(Node::Eq(it, zero)), x],
                    pad.under(&[*x], |pad| self.written_out(pad, b)),
                    parts.push(self.written_out(pad, a));
                    put[x as usize] = self.written_out(pad, &with[len - 1 - x as usize]);
                    self.written_out(pad, a),
                    |_: &mut antt_values::Machine, l: u32| Some(put[(len - 1 - l) as usize]);
                (dims.iter().rev()).fold(body, |t, i| self.m.out().named(Node::ExtLam(t), &[i.1]))
                (self.m.moved_by(*t, [len, depth, 0], &given))
                );
                ];
                for (x, a) in tele {
                for x in self.m.free(*t, false) {
                it.let_go(&mut todo, &mut leaf);
                let (a, b) = (
                let (a, t) = (self.written_out(pad, a), self.written_out(pad, t));
                let (len, depth) = (*len as u32, pad.depth);
                let (mut parts, depth) = (Vec::new(), pad.depth);
                let (r, label) = (self.written_out(pad, r), self.m.out().position(*k));
                let [a, x, y] = pad.under(&[i], |pad| [a, x, y].map(|e| self.written_out(pad, e)));
                let [it, zero, one] = [Node::Var(0), Node::Zero, Node::One].map(|n| self.mk(n));
                let b = pad.under(&[*x], |pad| self.written_out(pad, b));
                let b = pad.under(&[*x], |pad| self.written_out(pad, b));
                let body = pad.under(dims, |pad| self.written_out(pad, body));
                let f = self.written_out(pad, f);
                let faces = [
                let given =
                let i = pad.fresh(self.m.name("x"));
                let labels = self.positions(parts.len());
                let labels = self.positions(parts.len());
                let leaf = leaf.get_or_insert_with(|| closed(Tm(0))).clone();
                let mut put = vec![Tm(0); self.m.terms.loose(*t) as usize];
                let p = self.written_out(pad, p);
                pad.depth = depth;
                self.m.out().lam(x.1, Binder::Term, b)
                self.m.out().let_in(x.1, a, t, b)
                self.m.out().named(Node::Ext(1, a, &faces), &[i.1])
                self.m.out().pi(x.1, a, b)
                self.mk(Node::Proj(r, label))
                self.mk(Node::RecTy(labels, &parts))
                self.over_all(pad, args, |el, args| el.m.out().app(f, args))
                self.over_all(pad, dims, |el, dims| el.mk(Node::ExtApp(p, dims)))
                self.over_all(pad, fields, |el, fields| el.mk(Node::Con(*c, fields)))
                self.over_all(pad, parts, |el, parts| el.mk(Node::Rec(labels, parts)))
                self.written_out(pad, &with[len - 1 - x as usize])
                todo.push(std::mem::replace(e, leaf));
                }
                }
            if !matches!(**e, X::Var(_) | X::Closed(_)) {
            if let Some(it) = Rc::get_mut(&mut it) {
            let outer = std::mem::replace(&mut self.levels[x.0], l);
            let t = self.written_out(pad, e);
            pad.stack.push(t);
            self.outer.push(outer);
            X::App(f, all) | X::On(f, all) => [f].into_iter().chain(all).for_each(take),
            X::App(f, args) => {
            X::At(_, with, _) => Rc::get_mut(with).into_iter().flatten().for_each(take),
            X::At(t, ..) if self.m.terms.loose(*t) == 0 => *t,
            X::At(t, with, len) => {
            X::At(t, with, len) if let Some(x) = self.m.terms.var(*t) => {
            X::Closed(t) => *t,
            X::Con(_, all) | X::Tuple(all) => all.iter_mut().for_each(take),
            X::Con(c, fields) => {
            X::Cube(dims, body) => {
            X::Lam(_, a) | X::Proj(a, _) | X::Cube(_, a) => [a].into_iter().for_each(take),
            X::Lam(x, b) => {
            X::Let(_, a, b, c) | X::Path(a, b, c) => [a, b, c].into_iter().for_each(take),
            X::Let(x, a, t, b) => {
            X::On(p, dims) => {
            X::Path(a, x, y) => {
            X::Pi(_, a, b) => [a, b].into_iter().for_each(take),
            X::Pi(x, a, b) => {
            X::Proj(r, k) => {
            X::Times(tele) => tele.iter_mut().map(|it| &mut it.1).for_each(take),
            X::Times(tele) => {
            X::Tuple(parts) => {
            X::Var(_) | X::Closed(_) => {}
            X::Var(x) => self.m.out().var(pad.depth - 1 - pad.levels[x.0]),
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
        &mut self,
        (all.iter().zip(self.outer.drain(from..))).for_each(|(x, l)| self.levels[x.0] = l);
        all: &[E],
        closed(self.mk(Node::Type(l)))
        for (x, l) in all.iter().zip(depth..) {
        for e in all {
        found
        let (depth, from) = (self.depth, self.outer.len());
        let (mut todo, mut leaf) = (Vec::new(), None);
        let found = f(self);
        let from = pad.stack.len();
        let t = make(self, &pad.stack[from..]);
        let take = |e: &mut E| {
        make: impl FnOnce(&mut Self, &[Tm]) -> Tm,
        match &**e {
        match self {
        pad.stack.truncate(from);
        pad: &mut Pad,
        Rc::new(X::Let(*x, a.clone(), t.clone(), b))
        self.depth += all.len() as u32;
        self.depth = depth;
        self.let_go(&mut todo, &mut leaf);
        self.levels.push(0);
        self.m.deeper();
        t
        V(self.levels.len() - 1, name)
        while let Some(mut it) = todo.pop() {
        }
        }
        }
        }
        }
        };
    (all.iter().rev()).fold(body, |b, (x, a, t)| {
    (tele.iter().rev()).fold(end, |b, (x, a)| Rc::new(X::Pi(*x, a.clone(), b)))
    ) -> Tm {
    /// a term, with what stands for its variables, the outermost first: so many of these
    /// Its parts that have parts go onto the list, and `leaf` stands in their places.
    /// records and their types, labeled by position
    /// the levels that binders hide; terms that wait for their nodes
    /// The node that `make` makes of them.
    all.iter().map(|&x| var(x)).collect()
    all.iter().rev().fold(body, |b, &x| Rc::new(X::Lam(x, b)))
    App(E, Vec<E>),
    At(Tm, Rc<[E]>, usize),
    Closed(Tm),
    Con(ConId, Vec<E>),
    Cube(Vec<V>, E),
    depth: u32,
    fn drop(&mut self) {
    fn let_go(&mut self, todo: &mut Vec<E>, leaf: &mut Option<E>) {
    fn over_all(
    fn under<T>(&mut self, all: &[V], f: impl FnOnce(&mut Pad) -> T) -> T {
    Lam(V, E),
    Let(V, E, E, E),
    levels: Vec<u32>,
    On(E, Vec<E>),
    outer: Vec<u32>,
    Path(E, E, E),
    Pi(V, E, E),
    Proj(E, usize),
    pub fn fresh(&mut self, name: Name) -> V {
    pub fn universe_text(&mut self, l: Level) -> E {
    pub fn written_out(&mut self, pad: &mut Pad, e: &E) -> Tm {
    Rc::new(X::App(f.clone(), args.into_iter().collect()))
    Rc::new(X::Closed(t))
    Rc::new(X::Proj(r.clone(), k))
    Rc::new(X::Tuple(all.into_iter().collect()))
    Rc::new(X::Var(x))
    stack: Vec<Tm>,
    tele.iter().map(|it| it.0).collect()
    Times(Tele),
    Tuple(Vec<E>),
    Var(V),
    }
    }
    }
    }
    }
    }
    }
    })
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Closed terms written with named variables.
/// Frees by a loop, since a telescope nests as deep as it is long.
/// Variables, and where each is bound in the term that is being written.
impl Drop for X {
impl El<'_, '_> {
impl Pad {
impl X {
pub enum X {
pub fn app(f: &E, args: impl IntoIterator<Item = E>) -> E {
pub fn bound(tele: &[(V, E)]) -> Vec<V> {
pub fn closed(t: Tm) -> E {
pub fn lams(all: &[V], body: E) -> E {
pub fn lets(all: &[(V, E, E)], body: E) -> E {
pub fn pis(tele: &[(V, E)], end: E) -> E {
pub fn proj(r: &E, k: usize) -> E {
pub fn tuple(all: impl IntoIterator<Item = E>) -> E {
pub fn var(x: V) -> E {
pub fn vars(all: &[V]) -> Vec<E> {
pub struct Pad {
pub struct V(usize, Name);
pub type E = Rc<X>;
pub type Tele = Vec<(V, E)>;
use antt_values::{Binder, ConId, Level, Name, Node, Tm};
use crate::El;
use std::rc::Rc;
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
