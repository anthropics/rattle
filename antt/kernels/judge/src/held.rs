























                        let below = g.symbol_info(p).below.iter().map(|row| row[1].count_ones());
                        self.meter.tick(8 + u64::from(below.sum::<u32>()) / 16);
                        self.spans.clear();
                        span.add(g.symbol_info(p));
                    for p in g.greatest(held) {
                    if self.spans.len() * span.0.len() > ROOM {
                    let it = all(self);
                    let mut span = Span::default();
                    self.included.put(key, 1 + u64::from(it));
                    self.meter.tick(wide as u64 / 16);
                    self.spans.insert(held, span);
                    }
                    }
                .again([6, a.0, b.0], |pen| g.assume_all(pen, all).0);
                .build(&mut self.pen)
                .terms
                bound,
                derived,
                if !self.spans.contains_key(&held) || cfg!(antt_plain_way) {
                if self.included.get(key) == 0 || cfg!(antt_plain_way) {
                rank,
                self.included.get(key) == 2
                self.spans[&held].has(g.symbol_info(q))
                }
                }
            (Body::Sealed, Node::Sub(a, ..)) => a,
            (p.below.iter()).for_each(|&[j, bits]| *self.0.entry(j).or_default() |= bits);
            ..=4 => all(self),
            _ => self.ty,
            _ => {
            _ if held == part => true,
            all.push(p);
            all.retain(|&p| span.add(self.symbol_info(p)));
            all.reverse();
            all.sort_unstable_by_key(|&p| std::cmp::Reverse(p));
            bound.iter().for_each(|&q| _ = span.add(g.symbol_info(q)));
            false
            g.symbol_info(p).below.to_vec()
            install_symbol(&g, meter, &it)
            let (rank, derived) = Default::default();
            let all = Vec::from_iter(g.greatest(a).chain(g.greatest(b)));
            let both = self
            let it = Symbol {
            let mut rows = Vec::from_iter(span.0.into_iter().map(<[u32; 2]>::from));
            let mut span = Span::default();
            let mut span = Span::default();
            ref few if few.len() <= 4 => few.iter().any(|&p| g.entails(SymId(p), q)),
            return Held(a.0.max(b.0));
            rows
            rows.sort_unstable();
            self.joined.put(key, both.into());
            self.meter.tick(64 * all.len() as u64);
            wide => {
            }
            }
            };
        .for_each(|&q| meter.tick(1 + g.symbol_info(q).below.len() as u64 / 16));
        .try_update(Relaxed, Relaxed, |n| n.checked_add(1))
        .unwrap_or_else(|_| limit(Limit::Ids));
        [p, ref others @ ..] if others.iter().all(|&q| g.entails(p, q)) => {
        _ => below.push([number / 32, 1 << (number % 32)]),
        _ => {
        assert!(install().is_ok());
        assert!(met.is_err_and(|it| it.downcast_ref() == Some(&Limit::Ids)));
        bits.is_some_and(|bits| bits >> (p.number % 32) & 1 == 1)
        g.next_symbol.0.store(u32::MAX - 1, Relaxed);
        Held(b.list(&Vec::from_iter(all.iter().map(|p| p.0))).0)
        Held(self.face.load(Relaxed))
        Held(self.joined.get(key) as u32)
        if a == b || a == Held::NONE || b == Held::NONE {
        if all.len() > 1 {
        if new {
        if self.joined.get(key) == 0 || cfg!(antt_plain_way) {
        let (g, key) = (self.g, [u64::from(a.0) << 32 | u64::from(b.0)]);
        let (g, key) = (self.g, [u64::from(part.0) << 32 | u64::from(held.0)]);
        let (g, meter) = (Globals::new(1 << 20), &mut Meter::default());
        let (p, q) = (self.symbol_info(p), self.symbol_info(q).number);
        let all = |m: &mut Self| g.greatest(part).all(|q| m.symbol_holds(held, q));
        let bits = self.0.get(&(p.number / 32));
        let bound = g.terms.build(&mut Pen::default()).mk(Node::Top);
        let g = self.g;
        let met = catch_unwind(AssertUnwindSafe(install));
        let mut install = || {
        let new = !self.has(p);
        let row = p.below.binary_search_by_key(&(q / 32), |row| row[0]);
        match (self.body, terms.node(self.ty)) {
        match *self.terms.list(List(held.0)) {
        match self.terms.list(List(part.0)).len() {
        n => !matches!(n, Node::Top | Node::And(..)),
        new
        Node::Sym(p) => {
        return Err(No("InvalidSeal"));
        row.is_ok_and(|at| p.below[at][1] >> (q % 32) & 1 == 1)
        self.symbol(p).derived.get().expect("an installed symbol")
        self.terms.list(List(held.0)).iter().map(|&p| SymId(p))
        Some(row) if row[0] == number / 32 => row[1] |= 1 << (number % 32),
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
    #[test]
    (symbol.derived).get_or_init(|| Box::new(SymbolInfo { number, below }));
    // (its number is above theirs)
    // (the later first, so that what they entail is passed over)
    /// Adds what the symbol entails. False: it was there.
    /// Of a sealed constant: the symbols under which it opens.
    /// The least set that holds them all. Besides itself a symbol entails earlier ones alone.
    /// The type of a reference: of a sealed constant, the base of its subtype.
    /// what the symbol entails, itself too: bit k of the row [j, bits] is the symbol of number 32 j + k; in the order of j
    /// Whether all of `part` holds.
    all.iter()
    below: Box<[[u32; 2]]>,
    bound.sort_unstable_by_key(|&q| std::cmp::Reverse(q));
    charge(g, meter, &bound);
    charge(g, meter, &face);
    def.face.store(face.0, Relaxed);
    fn add(&mut self, p: &SymbolInfo) -> bool {
    fn has(&self, p: &SymbolInfo) -> bool {
    fn no_number_of_a_symbol_is_given_twice() {
    fn symbol_info(&self, p: SymId) -> &SymbolInfo {
    let below = below.into();
    let face = conjunction(g, psi)?;
    let face = g.assume_all(&mut g.terms.build(pen), face);
    let mut all = Vec::new();
    let mut below = match bound[..] {
    let mut bound = conjunction(g, symbol.bound)?;
    let Node::Sub(_, psi, _) = g.terms.node(def.ty) else {
    let number = (g.next_symbol.0)
    let other = any_node(&g.terms, psi, &mut Default::default(), |n| match n {
    match below.last_mut() {
    number: u32,
    Ok(())
    Ok(())
    Ok(all)
    pub const NONE: Held = Held(0);
    pub fn assume_all(&self, b: &mut Builder, mut all: Vec<SymId>) -> Held {
    pub fn entails(&self, p: SymId, q: SymId) -> bool {
    pub fn face(&self) -> Held {
    pub fn greatest(&self, held: Held) -> impl Iterator<Item = SymId> {
    pub fn includes(&mut self, held: Held, part: Held) -> bool {
    pub fn join(&mut self, a: Held, b: Held) -> Held {
    pub fn reference_type(&self, terms: &Terms) -> Tm {
    pub fn symbol_holds(&mut self, held: Held, q: SymId) -> bool {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use super::*;
    want(!other, "InvalidSeal")?;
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
    });
    };
    };
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Proposition symbols and the sets of them that hold (sealed.md).
/// A set of symbols that is closed under the order, named by its greatest members: equal sets have one id in a task.
/// A set written out, in rows as those of [`SymbolInfo`].
/// About so many rows of sets are kept written out.
/// For the rows of all that they entail.
/// The symbols of a text ψ ::= Υ p | ⊤ | ψ ∧ ψ.
const ROOM: usize = 1 << 21;
fn charge(g: &Globals, meter: &mut Meter, all: &[SymId]) {
fn conjunction(g: &Globals, psi: Tm) -> Res<Vec<SymId>> {
impl Def {
impl Globals {
impl Held {
impl Machine<'_> {
impl Span {
mod tests {
pub fn install_seal(g: &Globals, pen: &mut Pen, meter: &mut Meter, def: &Def) -> Res {
pub fn install_symbol(g: &Globals, meter: &mut Meter, symbol: &Symbol) -> Res {
pub struct Held(pub u32);
pub struct Span(Map<u32, u32>);
pub struct SymbolInfo {
use crate::data::any_node;
use crate::globals::{Body, Def, Globals, SymId, Symbol};
use crate::hash::Map;
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::machine::Machine;
use crate::term::{Builder, List, Node, Pen, Terms, Tm};
use std::sync::atomic::Ordering::Relaxed;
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
