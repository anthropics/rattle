// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proposition symbols and the sets of them that hold (sealed.md).

use super::{Body, Def, Globals, ItemId, SymId};
use crate::data::any_node;
use crate::hash::Map;
use crate::machine::Machine;
use crate::term::{Builder, List, Node, Pen, Terms, Tm};
use std::sync::atomic::Ordering::Relaxed;

/// A set of symbols that is closed under the order, named by its greatest members: equal sets have one id, in all threads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Held(pub u32);

impl Held {
    pub const NONE: Held = Held(0);
}

pub(super) struct SymbolInfo {
    number: u32,
    /// by which sets are written: numbers and ids turn on the order of loading
    rank: u128,
    /// what the symbol entails, itself too: bit k of the row [j, bits] is the symbol of number 32 j + k; in the order of j
    below: Box<[[u32; 2]]>,
    bound: Box<[SymId]>,
}

impl SymbolInfo {
    fn entails(&self, q: &SymbolInfo) -> bool {
        let row = self
            .below
            .binary_search_by_key(&(q.number / 32), |row| row[0]);
        row.is_ok_and(|at| self.below[at][1] >> (q.number % 32) & 1 == 1)
    }
}

/// The symbols of a text ψ ::= Υ p | ⊤ | ψ ∧ ψ.
fn conjunction(g: &Globals, psi: Tm) -> Vec<SymId> {
    let mut all = Vec::new();
    any_node(&g.terms, psi, &mut Default::default(), |n| {
        all.extend(if let Node::Sym(p) = n { Some(p) } else { None });
        false
    });
    all
}

pub(super) fn symbol(g: &Globals, rank: u128, bound: Tm) -> Box<SymbolInfo> {
    let (under, number) = (conjunction(g, bound), g.next_symbol.0.fetch_add(1, Relaxed));
    let rows = under.iter().flat_map(|&q| &g.symbol(q).below);
    let mut below = Vec::from_iter(rows.copied().chain([[number / 32, 1 << (number % 32)]]));
    below.sort_by_key(|row| row[0]);
    below.dedup_by(|row, kept| {
        let same = row[0] == kept[0];
        kept[1] |= if same { row[1] } else { 0 };
        same
    });
    let below = below.into();
    Box::new(SymbolInfo {
        number,
        rank,
        below,
        bound: under.into(),
    })
}

/// Of the type of a sealed constant.
pub(super) fn face_of(g: &Globals, pen: &mut Pen, ty: Tm) -> Held {
    let Node::Sub(_, psi, _) = g.terms.node(ty) else {
        unreachable!("a seal")
    };
    g.assume_all(&mut g.terms.build(pen), conjunction(g, psi))
}

impl Globals {
    pub(super) fn greatest(&self, held: Held) -> impl Iterator<Item = SymId> {
        self.terms.list(List(held.0)).iter().map(|&p| SymId(p))
    }

    pub(super) fn entails(&self, p: SymId, q: SymId) -> bool {
        self.symbol(p).entails(self.symbol(q))
    }

    /// Without those that another entails.
    pub(super) fn greatest_of(&self, all: &[SymId]) -> Vec<SymId> {
        let infos = Vec::from_iter(all.iter().map(|&p| self.symbol(p)));
        let bound = Vec::from_iter(
            infos
                .iter()
                .filter(|p| *p.below != [[p.number / 32, 1 << (p.number % 32)]]),
        );
        let covered = |p: &SymbolInfo| bound.iter().any(|q| q.number > p.number && q.entails(p));
        let both = all.iter().zip(&infos);
        both.filter(|it| !covered(it.1)).map(|it| *it.0).collect()
    }

    /// The least set that holds them all. A symbol entails earlier ones alone.
    pub(super) fn assume_all(&self, b: &mut Builder, mut all: Vec<SymId>) -> Held {
        if all.len() > 1 {
            all.sort_unstable_by_key(|&p| std::cmp::Reverse(self.symbol(p).number));
            let mut span = Span::default();
            all.retain(|&p| span.add(self.symbol(p)));
