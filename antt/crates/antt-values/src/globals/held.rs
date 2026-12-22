






















                        let below = below.sum::<u32>() as usize;
                        let below = g.symbol(p).below.iter().map(|row| row[1].count_ones());
                        members += below;
                        self.meter.tick(8 + below as u64 / 16);
                        self.spans.clear();
                        span.add(g.symbol(p));
                    for p in g.greatest(held) {
                    if self.spans.len() * members > ROOM {
                    let (mut span, mut members) = (Span::default(), 0);
                    self.spans.insert(held, span);
                    }
                    }
                .again([6, a.0, b.0], |pen| g.assume_all(pen, all).0);
                .build(&mut self.pen)
                .filter(|p| *p.below != [[p.number / 32, 1 << (p.number % 32)]]),
                .iter()
                .terms
                if !self.spans.contains_key(&held) {
                self.spans[&held].has(g.symbol(q))
                }
            (Body::Sealed, Node::Sub(a, ..)) => a,
            (p.below.iter()).for_each(|&[j, bits]| *self.0.entry(j).or_default() |= bits);
            (self.g.greatest(held)).for_each(|p| _ = span.1.add(self.g.symbol(p)));
            *span = (held, Span::default());
            .below
            .binary_search_by_key(&(q.number / 32), |row| row[0]);
            _ => self.ty,
            _ => {
            all.retain(|&p| span.add(self.symbol(p)));
            all.sort_unstable_by_key(|&p| (self.symbol(p).rank, self.outer(ItemId(p.0)).1));
            all.sort_unstable_by_key(|&p| std::cmp::Reverse(self.symbol(p).number));
            infos
            let all = Vec::from_iter(g.greatest(a).chain(g.greatest(b)));
            let both = self
            let mut span = Span::default();
            ref few if few.len() <= 4 => few.iter().any(|&p| g.entails(SymId(p), q)),
            return Held(a.0.max(b.0));
            self.joined.put(key, both.into());
            self.meter.tick(64 * all.len() as u64);
            self.ranks_are_read(&all);
            }
        &self.g.symbol(p).bound
        );
        all.extend(if let Node::Sym(p) = n { Some(p) } else { None });
        below,
        bits.is_some_and(|bits| bits >> (p.number % 32) & 1 == 1)
        both.filter(|it| !covered(it.1)).map(|it| *it.0).collect()
        bound: under.into(),
        false
        held == part || self.g.greatest(part).all(|q| self.symbol_holds(held, q))
        Held(b.list(&Vec::from_iter(all.iter().map(|p| p.0))).0)
        Held(self.joined.get(key) as u32)
        if a == b || a == Held::NONE || b == Held::NONE {
        if all.len() > 1 {
        if new {
        if self.joined.get(key) == 0 {
        if span.0 != held {
        kept[1] |= if same { row[1] } else { 0 };
        let (g, key) = (self.g, [u64::from(a.0) << 32 | u64::from(b.0)]);
        let bits = self.0.get(&(p.number / 32));
        let both = all.iter().zip(&infos);
        let bound = Vec::from_iter(
        let covered = |p: &SymbolInfo| bound.iter().any(|q| q.number > p.number && q.entails(p));
        let g = self.g;
        let infos = Vec::from_iter(all.iter().map(|&p| self.symbol(p)));
        let new = !self.has(p);
        let row = self
        let same = row[0] == kept[0];
        match (self.body, terms.node(self.ty)) {
        match *self.terms.list(List(held.0)) {
        new
        number,
        rank,
        row.is_ok_and(|at| self.below[at][1] >> (q.number % 32) & 1 == 1)
        same
        self.g.greatest(part).all(|q| span.1.has(self.g.symbol(q)))
        self.sym(p.0);
        self.symbol(p).entails(self.symbol(q))
        self.terms.list(List(held.0)).iter().map(|&p| SymId(p))
        unreachable!("a seal")
        }
        }
        }
        }
        }
        }
        }
    /// Adds what the symbol entails. False: it was there.
    /// by which sets are written: numbers and ids turn on the order of loading
    /// The least set that holds them all. A symbol entails earlier ones alone.
    /// The same, at no cost to the task. `span`: of the set that was last asked about.
    /// The symbols of its bound, as that is written.
    /// The type of a reference: of a sealed constant, the base of its subtype.
    /// what the symbol entails, itself too: bit k of the row [j, bits] is the symbol of number 32 j + k; in the order of j
    /// Whether all of `part` holds.
    /// Without those that another entails.
    all
    any_node(&g.terms, psi, &mut Default::default(), |n| {
    below.dedup_by(|row, kept| {
    below.sort_by_key(|row| row[0]);
    below: Box<[[u32; 2]]>,
    bound: Box<[SymId]>,
    Box::new(SymbolInfo {
    fn add(&mut self, p: &SymbolInfo) -> bool {
    fn entails(&self, q: &SymbolInfo) -> bool {
    fn has(&self, p: &SymbolInfo) -> bool {
    g.assume_all(&mut g.terms.build(pen), conjunction(g, psi))
    let (under, number) = (conjunction(g, bound), g.next_symbol.0.fetch_add(1, Relaxed));
    let below = below.into();
    let mut all = Vec::new();
    let mut below = Vec::from_iter(rows.copied().chain([[number / 32, 1 << (number % 32)]]));
    let Node::Sub(_, psi, _) = g.terms.node(ty) else {
    let rows = under.iter().flat_map(|&q| &g.symbol(q).below);
    number: u32,
    pub const NONE: Held = Held(0);
    pub fn bound_of(&self, p: SymId) -> &'h [SymId] {
    pub fn includes(&mut self, held: Held, part: Held) -> bool {
    pub fn symbol_holds(&mut self, held: Held, q: SymId) -> bool {
    pub(crate) fn includes_by(&self, span: &mut (Held, Span), held: Held, part: Held) -> bool {
    pub(crate) fn join(&mut self, a: Held, b: Held) -> Held {
    pub(super) fn assume_all(&self, b: &mut Builder, mut all: Vec<SymId>) -> Held {
    pub(super) fn entails(&self, p: SymId, q: SymId) -> bool {
    pub(super) fn greatest(&self, held: Held) -> impl Iterator<Item = SymId> {
    pub(super) fn greatest_of(&self, all: &[SymId]) -> Vec<SymId> {
    pub(super) fn reference_type(&self, terms: &Terms) -> Tm {
    rank: u128,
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
    })
    });
    });
    };
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Proposition symbols and the sets of them that hold (sealed.md).
/// A set of symbols that is closed under the order, named by its greatest members: equal sets have one id, in all threads.
/// A set written out, in rows as those of [`SymbolInfo`].
/// About so many members of sets are kept written out.
/// Of the type of a sealed constant.
/// The symbols of a text ψ ::= Υ p | ⊤ | ψ ∧ ψ.
const ROOM: usize = 1 << 23;
fn conjunction(g: &Globals, psi: Tm) -> Vec<SymId> {
impl Def {
impl Globals {
impl Held {
impl Span {
impl SymbolInfo {
impl<'h> Machine<'h> {
pub struct Held(pub u32);
pub struct Span(Map<u32, u32>);
pub(super) fn face_of(g: &Globals, pen: &mut Pen, ty: Tm) -> Held {
pub(super) fn symbol(g: &Globals, rank: u128, bound: Tm) -> Box<SymbolInfo> {
pub(super) struct SymbolInfo {
use crate::data::any_node;
use crate::hash::Map;
use crate::machine::Machine;
use crate::term::{Builder, List, Node, Pen, Terms, Tm};
use std::sync::atomic::Ordering::Relaxed;
use super::{Body, Def, Globals, ItemId, SymId};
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
