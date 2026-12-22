




























                    conjunction(face).is_some_and(|ids| ids.iter().all(|&q| a.cof.has(set, q)));
                a.cof.open.insert((set, word(face)), it);
                all.remove(k);
                it
                let it =
                Rows::new()
                written_out(&greatest)
            (self.names, self.open) = Default::default();
            .cof
            .copied()
            .entry(id)
            .for_each(|&[j, bits]| span[j as usize] |= bits);
            .get(&(set, word(face)))
            .iter()
            .open
            .or_insert_with(|| shared().unwrap_or_else(|| stop(Stop::No(EXPECTED_COFIBRATION))))
            .take_while(|_| new)
            .unwrap_or_else(|| {
            1
            1 + atoms() / 8
            _ => return None,
            CAND => work.extend([kid(t, 0), kid(t, 1)]),
            CAND if weight(t) > 32 && !seen.insert(word(t)) => {}
            CLO => work.push(kid(t, 0)),
            CLO if !seen.insert(word(t)) => {}
            if all[..k].iter().any(|p| in_rows(&p.below, all[k].number)) {
            let rows = if greatest.len() > FEW {
            return set == ALL;
            s.sets.len() as u64 + 1
            s.sets.push(Set { greatest, rows });
            self.near.clear();
            self.sets.clear();
            set => set.greatest.iter().any(|p| in_rows(&p.below, q)),
            set if set.greatest.len() > FEW => in_rows(&set.rows, q),
            SYM => all.push(aux(t)),
            TOP => {}
            }
            } else {
            }),
            };
        .chain(front.max(before.saturating_sub(64))..before)
        .entry(Vec::from_iter(greatest.iter().map(|p| p.number)))
        .find(|&k| same(all[k], clause))
        .is_ok_and(|at| rows[at][1] >> (q % 32) & 1 == 1)
        .names
        .or_insert_with(|| {
        .unwrap_or(all.len())
        _ => below.push([number / 32, 1 << (number % 32)]),
        a,
        below: below[..].into(),
        bytes.iter().for_each(|&b| self.write_u64(b.into()))
        CAND => a
        CAND if weight(face) < 8 => opens(a, cx, kid(face, 0)) && opens(a, cx, kid(face, 1)),
        for k in (1..all.len()).rev() {
        greatest.extend_from_slice(&s.sets[set as usize - 2].greatest);
        HashSet::<u64, BuildHasherDefault<Mix>>::default(),
        if !self.sets.is_empty() {
        if self.near.len() > 3000 {
        if set <= ALL {
        if weight(cx) > 128 && matches!(tag(phi), CEQ | FVAR) {
        kept[1] |= if next[0] == kept[0] { next[1] } else { 0 };
        let new = span[p.number as usize / 32] >> (p.number % 32) & 1 == 0;
        let q = self.symbol(id).number;
        let shared = || self.symbols.read().unwrap().get(&id).cloned();
        let wide = u128::from(self.0 ^ n) * 0x9E37_79B9_7F4A_7C15;
        match &self.sets[set as usize - 2] {
        match tag(t) {
        new
        next[0] == kept[0]
        number,
        other => other == TOP,
        p.below
        p.below.iter().for_each(|row| span[row[0] as usize] = 0);
        return 0;
        return 0;
        return set;
        return;
        self.0
        self.0 = wide as u64 ^ (wide >> 64) as u64;
        self.assumed.clear();
        self.near
        self.write_u64(n.into())
        Some(row) if row[0] == number / 32 => row[1] |= 1 << (number % 32),
        stop(Stop::Limit(5))
        SYM => a.cof.has(set, aux(face)),
        vec![psi],
        Vec::new(),
        || std::iter::successors(Some(cx), |&c| (tag(c) == CAND).then(|| kid(c, 0))).count() as u64;
        }
        }
        }
        }
        }
        }
        } else {
        });
        },
    (0..front)
    );
    );
    // (only the rows that were written, since a session may have millions of symbols)
    /// a bit for each symbol, all zero outside `keep_greatest`
    /// the ids of the symbols that this task has assumed, for its reads
    /// the sets from 2 on, and their names by the numbers of their greatest members
    /// what it entails, itself too
    /// whether a seal is open in a set
    /// written out, if those are many
    a.cof.begin_task();
    a.cof.has(set_of(cx), id)
    all.retain(|p| {
    all.sort_unstable_by_key(|p| std::cmp::Reverse(p.number));
    aux(if tag(cx) == CAND { kid(cx, 1) } else { cx })
    below: Box<[[u32; 2]]>,
    conjunction(face).is_some()
    fn finish(&self) -> u64 {
    fn has(&mut self, set: u64, id: u64) -> bool {
    fn symbol(&mut self, id: u64) -> &Arc<Symbol> {
    fn write(&mut self, bytes: &[u8]) {
    fn write_u32(&mut self, n: u32) {
    fn write_u64(&mut self, n: u64) {
    for p in all {
    greatest: Vec<Arc<Symbol>>,
    ids.retain(|&q| !s.has(set, q));
    if all.len() <= 2 * FEW {
    if all.len() > 1 << 20 {
    if has_atoms(marks(phi)) {
    if ids.is_empty() {
    if set > ALL {
    keep_greatest(&mut all, &mut a.cof.span);
    keep_greatest(&mut greatest, &mut s.span);
    let (mut work, mut all, mut seen) = (
    let (set, s) = (set_of(cx), &mut a.cof);
    let atoms =
    let front = before.min(64);
    let ids = conjunction(bound)?;
    let mut all = Vec::from_iter(ids.iter().map(|&q| a.cof.symbol(q).clone()));
    let mut greatest = Vec::from_iter(ids.iter().map(|&q| s.symbol(q).clone()));
    let mut rows = Rows::from_iter(all.iter().flat_map(|p| p.below.iter().copied()));
    let mut table = a.cof.symbols.write().unwrap();
    let name = *s
    let number = table.len() as u32;
    let rank = |r| (tag(r) == FVAR, tag(r), aux(r));
    let rank = |t| (former(t) == CAND, former(t) == COR);
    let set = set_of(cx);
    let Some(mut ids) = conjunction(phi) else {
    let work = greatest.len() as u64;
    marks & ATOMS != 0
    match below.last_mut() {
    match tag(face) {
    name
    names: Map<Vec<u32>, u64>,
    near: Map<u64, Arc<Symbol>>,
    number: u32,
    open: Map<(u64, u64), bool>,
    pub assumed: Vec<u64>,
    pub fn begin_task(&mut self) {
    pub symbols: Symbols,
    rank(kid(phi, 1)) < rank(kid(phi, 0))
    rank(r) > rank(s)
    rows
    rows.binary_search_by_key(&(q / 32), |row| row[0])
    rows.dedup_by(|next, kept| {
    rows.sort_by_key(|row| row[0]);
    rows: Rows,
    s.assumed.extend(&ids);
    sets: Vec<Set>,
    Some(all)
    Some(written_out(&all))
    span.resize(span.len().max(all[0].number as usize / 32 + 1), 0);
    span: Vec<u32>,
    table.entry(id).or_insert(Arc::new(Symbol {
    tick(
    tick(a, 1);
    tick(a, 8 * work);
    tick(a, ids.len() as u64);
    weight(phi) < 16 && !is_closure(phi)
    while let Some(t) = work.pop() {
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
    }));
    });
    });
    };
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[inline(always)]
#[inline(always)]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Proposition symbols and the sets of them that hold (sealed.md). All symbols are true in the model, so none of this is proved.
/// A set that is closed under the order.
/// Bit k of the row [j, bits] is the symbol of number 32 j + k; in the order of j.
/// Declares a symbol, with what its bound entails.
/// In the order 0, 1, then the variables by name.
/// Its truth is not worth a row. An atom costs a search of `cx`.
/// Leaves those that no other entails, the latest first.
/// Of a conjunction: atoms are assumed before a disjunction is split.
/// The ids in a conjunction of symbols and ⊤, a text or a value.
/// The set of `cx` with φ's, if φ is a conjunction of some symbols; else 0.
/// The set of all symbols; 0 is the empty one.
/// The shape rule of a seal's face.
/// The symbols of a session, by id. All its doors share one.
/// What a symbol's bound entails, if it is a conjunction of symbols.
/// Where the clause stands among the first `before`, or a place past the end. Long lists are searched at their two ends.
/// Whether the seal with this face, a text, is open.
const ALL: u64 = 1;
const FEW: usize = 4;
fn in_rows(rows: &[[u32; 2]], q: u32) -> bool {
fn keep_greatest(all: &mut Vec<Arc<Symbol>>, span: &mut Vec<u32>) {
fn written_out(all: &[Arc<Symbol>]) -> Rows {
impl Hasher for Mix {
impl State {
pub fn assume(a: &mut Advice, cx: T, phi: T) -> u64 {
pub fn conjunction(psi: T) -> Option<Vec<u64>> {
pub fn entailed(a: &mut Advice, bound: T) -> Option<Rows> {
pub fn has(a: &mut Advice, cx: T, id: u64) -> bool {
pub fn has_atoms(marks: u8) -> bool {
pub fn install(a: &mut Advice, id: u64, mut below: Rows) {
pub fn is_later(r: T, s: T) -> bool {
pub fn is_seal(face: T) -> bool {
pub fn is_small(a: &mut Advice, cx: T, phi: T) -> bool {
pub fn opens(a: &mut Advice, cx: T, face: T) -> bool {
pub fn place(a: &mut Advice, all: &[T], before: usize, clause: T) -> usize {
pub fn right_first(phi: T) -> bool {
pub fn set_of(cx: T) -> u64 {
pub struct Mix(u64);
pub struct State {
pub struct Symbol {
pub type Rows = Vec<[u32; 2]>;
pub type Symbols = Arc<RwLock<Map<u64, Arc<Symbol>>>>;
struct Set {
type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{Arc, RwLock};
use store::word;
use super::*;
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
