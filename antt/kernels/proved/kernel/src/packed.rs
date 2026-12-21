






        aux: 0,
        i += 1;
        i += 1;
        kids: Vec::with_capacity(16),
        let kids: [T; 0] = [];
        made,
        made.push(given[i]);
        out.push(crate::wire::uint(code, &mut at));
        step(h, &mut w, all[i]);
        w.aux = 0;
        w.aux = w.aux * PAIR + n / 8;
        w.kids.push(mk(h, BVAR, n / 4, &kids));
        w.kids.push(w.made[(n / 4) as usize]);
        w.kids.push(w.made[w.made.len() - (n / 4) as usize]);
        w.kids.truncate(0);
        w.made.push(mk(h, (n / 8) as u8, w.aux, &w.kids));
    /// numbers, as the wire writes them: see `step`
    /// of the next node
    /// the trees that are there at the start
    aux: u64,
    if n % 4 == 0 {
    kids: Vec<T>,
    let (all, mut w, mut i) = (numbers(&p.code), start(&p.given), 0);
    let (mut made, mut i) = (Vec::with_capacity(4 * given.len()), 0);
    let (mut out, mut at) = (Vec::with_capacity(code.len()), 0);
    made: Vec<T>,
    out
    pub code: Vec<u8>,
    pub given: Vec<T>,
    w.kids[0]
    while at < code.len() {
    while i < all.len() {
    while i < given.len() {
    Work {
    }
    }
    }
    }
    }
    } else if n % 4 == 1 {
    } else if n % 4 == 2 {
    } else if n % 8 == 7 {
    } else {
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A tree in a few bytes for each node. All that is proved of `unpack` is that it makes the same tree each time, in any heap.
/// A kid by its place from the end or from the start, a kid that is a variable, a half of the aux, or the tag, which ends the node.
/// The tree is the kid that is left over.
fn numbers(code: &Vec<u8>) -> Vec<u64> {
fn start(given: &Vec<T>) -> Work {
fn step(h: &mut Heap, w: &mut Work, n: u64) {
pub fn unpack(h: &mut Heap, p: &Packed) -> T {
pub struct Packed {
struct Work {
use crate::prelude::*;
use store::{Heap, mk};
}
}
}
}
}
}
