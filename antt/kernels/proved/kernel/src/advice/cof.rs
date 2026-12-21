// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proposition symbols and the sets of them that hold (sealed.md). All symbols are true in the model, so none of this is proved.
use super::*;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{Arc, RwLock};
use store::word;

#[derive(Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(b.into()))
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(n.into())
    }
    fn write_u64(&mut self, n: u64) {
        let wide = u128::from(self.0 ^ n) * 0x9E37_79B9_7F4A_7C15;
        self.0 = wide as u64 ^ (wide >> 64) as u64;
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// Bit k of the row [j, bits] is the symbol of number 32 j + k; in the order of j.
pub type Rows = Vec<[u32; 2]>;

pub struct Symbol {
    number: u32,
    /// what it entails, itself too
    below: Box<[[u32; 2]]>,
}

/// The symbols of a session, by id. All its doors share one.
pub type Symbols = Arc<RwLock<Map<u64, Arc<Symbol>>>>;

/// A set that is closed under the order.
#[derive(Default)]
struct Set {
    greatest: Vec<Arc<Symbol>>,
    /// written out, if those are many
    rows: Rows,
}

const FEW: usize = 4;
/// The set of all symbols; 0 is the empty one.
const ALL: u64 = 1;

#[derive(Default)]
pub struct State {
    pub symbols: Symbols,
    /// the ids of the symbols that this task has assumed, for its reads
    pub assumed: Vec<u64>,
    near: Map<u64, Arc<Symbol>>,
    /// the sets from 2 on, and their names by the numbers of their greatest members
    sets: Vec<Set>,
    names: Map<Vec<u32>, u64>,
    /// whether a seal is open in a set
    open: Map<(u64, u64), bool>,
    /// a bit for each symbol, all zero outside `keep_greatest`
    span: Vec<u32>,
}

fn in_rows(rows: &[[u32; 2]], q: u32) -> bool {
    rows.binary_search_by_key(&(q / 32), |row| row[0])
        .is_ok_and(|at| rows[at][1] >> (q % 32) & 1 == 1)
}

fn written_out(all: &[Arc<Symbol>]) -> Rows {
    let mut rows = Rows::from_iter(all.iter().flat_map(|p| p.below.iter().copied()));
    rows.sort_by_key(|row| row[0]);
    rows.dedup_by(|next, kept| {
        kept[1] |= if next[0] == kept[0] { next[1] } else { 0 };
        next[0] == kept[0]
    });
    rows
}

/// Leaves those that no other entails, the latest first.
fn keep_greatest(all: &mut Vec<Arc<Symbol>>, span: &mut Vec<u32>) {
    all.sort_unstable_by_key(|p| std::cmp::Reverse(p.number));
    if all.len() <= 2 * FEW {
        for k in (1..all.len()).rev() {
            if all[..k].iter().any(|p| in_rows(&p.below, all[k].number)) {
                all.remove(k);
            }
        }
        return;
    }
    span.resize(span.len().max(all[0].number as usize / 32 + 1), 0);
    all.retain(|p| {
        let new = span[p.number as usize / 32] >> (p.number % 32) & 1 == 0;
        p.below
            .iter()
            .take_while(|_| new)
            .for_each(|&[j, bits]| span[j as usize] |= bits);
        new
    });
    // (only the rows that were written, since a session may have millions of symbols)
    for p in all {
        p.below.iter().for_each(|row| span[row[0] as usize] = 0);
    }
}

/// The ids in a conjunction of symbols and ⊤, a text or a value.
pub fn conjunction(psi: T) -> Option<Vec<u64>> {
    let (mut work, mut all, mut seen) = (
        vec![psi],
        Vec::new(),
        HashSet::<u64, BuildHasherDefault<Mix>>::default(),
    );
    while let Some(t) = work.pop() {
        match tag(t) {
            TOP => {}
            SYM => all.push(aux(t)),
            CAND if weight(t) > 32 && !seen.insert(word(t)) => {}
            CAND => work.extend([kid(t, 0), kid(t, 1)]),
            CLO if !seen.insert(word(t)) => {}
            CLO => work.push(kid(t, 0)),
            _ => return None,
        }
    }
    Some(all)
}

pub fn set_of(cx: T) -> u64 {
    aux(if tag(cx) == CAND { kid(cx, 1) } else { cx })
}

impl State {
    pub fn begin_task(&mut self) {
        self.assumed.clear();
        if self.near.len() > 3000 {
            self.near.clear();
        }
        if !self.sets.is_empty() {
            self.sets.clear();
            (self.names, self.open) = Default::default();
        }
    }

    fn symbol(&mut self, id: u64) -> &Arc<Symbol> {
        let shared = || self.symbols.read().unwrap().get(&id).cloned();
        self.near
            .entry(id)
