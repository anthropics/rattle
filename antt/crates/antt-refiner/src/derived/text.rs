// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closed terms written with named variables.

use crate::El;
use antt_values::{Binder, ConId, Level, Name, Node, Tm};
use std::rc::Rc;

pub type E = Rc<X>;

#[derive(Clone, Copy)]
pub struct V(usize, Name);

pub type Tele = Vec<(V, E)>;

pub enum X {
    Var(V),
    Closed(Tm),
    /// a term, with what stands for its variables, the outermost first: so many of these
    At(Tm, Rc<[E]>, usize),
    App(E, Vec<E>),
    Pi(V, E, E),
    Lam(V, E),
    Let(V, E, E, E),
    Con(ConId, Vec<E>),
    /// records and their types, labeled by position
    Tuple(Vec<E>),
    Times(Tele),
    Proj(E, usize),
    Cube(Vec<V>, E),
    On(E, Vec<E>),
    Path(E, E, E),
}

impl X {
    /// Its parts that have parts go onto the list, and `leaf` stands in their places.
    fn let_go(&mut self, todo: &mut Vec<E>, leaf: &mut Option<E>) {
        let take = |e: &mut E| {
            if !matches!(**e, X::Var(_) | X::Closed(_)) {
                let leaf = leaf.get_or_insert_with(|| closed(Tm(0))).clone();
                todo.push(std::mem::replace(e, leaf));
            }
        };
        match self {
            X::Var(_) | X::Closed(_) => {}
            X::At(_, with, _) => Rc::get_mut(with).into_iter().flatten().for_each(take),
            X::App(f, all) | X::On(f, all) => [f].into_iter().chain(all).for_each(take),
            X::Pi(_, a, b) => [a, b].into_iter().for_each(take),
            X::Lam(_, a) | X::Proj(a, _) | X::Cube(_, a) => [a].into_iter().for_each(take),
            X::Let(_, a, b, c) | X::Path(a, b, c) => [a, b, c].into_iter().for_each(take),
            X::Con(_, all) | X::Tuple(all) => all.iter_mut().for_each(take),
            X::Times(tele) => tele.iter_mut().map(|it| &mut it.1).for_each(take),
        }
    }
}

/// Frees by a loop, since a telescope nests as deep as it is long.
impl Drop for X {
    fn drop(&mut self) {
        let (mut todo, mut leaf) = (Vec::new(), None);
        self.let_go(&mut todo, &mut leaf);
        while let Some(mut it) = todo.pop() {
            if let Some(it) = Rc::get_mut(&mut it) {
                it.let_go(&mut todo, &mut leaf);
            }
        }
    }
}

pub fn var(x: V) -> E {
    Rc::new(X::Var(x))
}

pub fn vars(all: &[V]) -> Vec<E> {
    all.iter().map(|&x| var(x)).collect()
}

pub fn bound(tele: &[(V, E)]) -> Vec<V> {
    tele.iter().map(|it| it.0).collect()
}

pub fn closed(t: Tm) -> E {
    Rc::new(X::Closed(t))
}

pub fn app(f: &E, args: impl IntoIterator<Item = E>) -> E {
    Rc::new(X::App(f.clone(), args.into_iter().collect()))
}

pub fn pis(tele: &[(V, E)], end: E) -> E {
    (tele.iter().rev()).fold(end, |b, (x, a)| Rc::new(X::Pi(*x, a.clone(), b)))
}

pub fn lams(all: &[V], body: E) -> E {
    all.iter().rev().fold(body, |b, &x| Rc::new(X::Lam(x, b)))
}

pub fn lets(all: &[(V, E, E)], body: E) -> E {
    (all.iter().rev()).fold(body, |b, (x, a, t)| {
        Rc::new(X::Let(*x, a.clone(), t.clone(), b))
    })
}

pub fn proj(r: &E, k: usize) -> E {
    Rc::new(X::Proj(r.clone(), k))
}

pub fn tuple(all: impl IntoIterator<Item = E>) -> E {
    Rc::new(X::Tuple(all.into_iter().collect()))
}

/// Variables, and where each is bound in the term that is being written.
#[derive(Default)]
pub struct Pad {
    levels: Vec<u32>,
    depth: u32,
    /// the levels that binders hide; terms that wait for their nodes
    outer: Vec<u32>,
    stack: Vec<Tm>,
}

impl Pad {
