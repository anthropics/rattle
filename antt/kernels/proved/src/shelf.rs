








                    .entry(word(next))
                    .or_insert_with(|| (4 * given.len() as u64 + 1, given.push(next)).0),
                *places
                .chain(ids.iter().map(|&id| key(DEF, id))),
                .for_each(|half| books::put(&mut code, &[8 * half + 7]));
                .for_each(|k| books::put(&mut code, &[number(made, k)]));
                .into_iter()
                .map(|(table, id)| id * 6 + table)
                .skip_while(|&half| half == 0)
                all.extend((k % 6 == 0).then(|| place(&s.g, k / 6)).flatten());
                let names = stored(&s.order, k);
                work.extend((0..len(names)).map(|i| aux(kid(names, i))));
            );
            .filter(move |n| n.tag == tag && n.a < 1 << 31)
            .filter(|&id| id < 1 << 31),
            .iter()
            .map(|n| n.a)
            .then_some(p.id)
            [aux(t) / PAIR, aux(t) % PAIR]
            begun.push((next, 0));
            books::named(p)
            books::put(&mut code, &[8 * u64::from(tag(t)) + 3]);
            break;
            def(held.at(symbol).swap(id as u32 + 1, Relaxed))
            if seen.insert(k) {
            kids.drain(kids.len() - n..)
            kids.push(
            kids.push(4 * aux(next) + 2);
            kids.push(4 * made);
            kids.push(n);
            made += 1;
            places.insert(word(t), 4 * made);
            }
        );
        *n += 1;
        // (a seal's own symbol is as a rule its newest)
        // (antt-core sends a body late only if nothing opens it)
        _ => false,
        Body::Def(_, 0, ..) => !p.trusted && p.nodes.len() >= LARGE[0],
        Body::Gift(_) => !p.trusted && p.nodes.len() >= LARGE[1],
        Body::Judge(..) => true,
        code: code.clone(),
        given: given.clone(),
        ids = Vec::from_iter(named(49).max().map_or(Some(id), |symbol| {
        ids.extend(named(49).filter_map(|symbol| def(held.get(symbol)?.load(Relaxed))));
        if tag(next) == BVAR {
        let mut seen = HashSet::new();
        let mut work = Vec::from_iter(
        let Some((t, n)) = begun.last_mut() else {
        matches!(p.body, Body::BindOp(..))
        next = kid(*t, *n);
        p.nodes
        root,
        Vec::<(T, usize)>::with_capacity(64),
        Vec::<u64>::with_capacity(128),
        while let Some((t, n)) = begun.pop_if(|it| it.1 == len(it.0)) {
        while let Some(k) = work.pop() {
        }
        }
        }
        } else if !store::owns(draft, next) {
        } else if let Some(&n) = places.get(&word(next)) {
        } else {
        }));
        };
    );
    );
    // (copies have no room to spare)
    // the nodes that are begun, each with how many of its kids are; and the numbers of those kids, a made one's by its count
    all
    all.dedup();
    all.sort_unstable();
    books::put(&mut code, &[number(made, kids[0])]);
    ids
    ids.extend(
    ids.retain(|&id| place(g, id).is_some());
    if let (Body::Def(_, 2, ..), &[id]) = (&p.body, &ids[..]) {
    if stops >= TRIES {
    let (mut begun, mut kids, mut next) = (
    let (mut given, mut code, mut made) = (Vec::new(), Vec::with_capacity(1024), 0);
    let absent = |row| tag(row) == LIST && is_late(row);
    let def = |n: u32| u64::from(n).checked_sub(1);
    let mut all = Vec::from_iter(ids.iter().filter_map(|&id| place(&s.g, id)));
    let mut ids = Vec::from_iter(named(1).filter(|&id| absent(stored(&g.pages, key(DEF, id)))));
    let mut places = Map::with_capacity_and_hasher(256, Default::default());
    let named = |tag| {
    let number = |made: u64, n: u64| if n.is_multiple_of(4) { 4 * made - n } else { n };
    loop {
    match p.body {
    Packed {
    shelf_place(stored(&g.pages, key(DEF, id)))
    }
    }
    }
    }
    }
    } else {
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Like advice, this file is trusted only to keep no tree between calls.
//! Most of a library is proofs behind seals that nothing opens. So a large body stays packed until a part other than its seal
//! names it or the seal's symbol, or a task asks for it.
//! Which bodies go on the shelf, how they are packed, and when they come back. `admit::packs` tests the packing.
/// A task that has stopped for so many bodies gets all on which it rests.
/// By symbol: 1 + the id that its seal holds, or 0.
/// Spells out the nodes that lie in the draft heap; all others are given.
/// The definitions to take from the shelf before the part is tried.
/// The fewest nodes that are worth packing: of a definition, which is unpacked once it is named, and of a late body.
/// The part is loaded in the draft heap.
/// The places of those that are still there, for a task that has stopped so many times.
const LARGE: [usize; 2] = if cfg!(miri) { [16, 1] } else { [8192, 32] };
const TRIES: usize = 8;
fn place(g: &G, id: u64) -> Option<usize> {
pub fn due(held: &Held, g: &G, p: &Part) -> Vec<u64> {
pub fn is_drafted(p: &Part) -> bool {
pub fn pack(draft: &Heap, root: T) -> Packed {
pub fn places(s: &admit::Session, p: &Part, ids: &[u64], stops: usize) -> Vec<usize> {
pub type Held = Board<AtomicU32>;
type Map<X> = HashMap<u64, X, std::hash::BuildHasherDefault<advice::cof::Mix>>;
use crate::*;
use kernel::advice::door::{Board, is_late, shelf_place};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use store::{Heap, T, aux, kid, len, tag, word};
}
}
}
}
}
