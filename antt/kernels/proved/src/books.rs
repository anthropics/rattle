// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Costs, reads, ranks and heights, the bytes of an answer, and the built-in definitions.
use crate::grammar::{Res, want};
use crate::*;
use kernel::advice::door::{BODY, INTERFACE, NATIVE};
use std::collections::{BinaryHeap, HashMap};
use std::sync::atomic::Ordering::Relaxed;
use store::{T, aux, kid, len, tag};

/// Units of work in a step of the wire.
const A_STEP: u64 = 7;

pub fn key_of(p: &Part) -> u64 {
    match p.body {
        Body::Data(..) => key(DATA, p.id),
        Body::Record(..) => key(RECORD, p.id),
        Body::BindSort(x) => key(NAT, x),
        Body::BindOp(..) => key(APP, p.id),
        _ => key(DEF, p.id),
    }
}

/// A definition's rank, the data declarations that a part's texts eliminate or have literals of, and what a symbol's bound entails.
pub struct Notes(Option<u128>, Vec<u64>, Option<advice::cof::Rows>);

pub fn notes(a: &mut Advice, items: &Items, p: &Part, row: T, frame: &[u8]) -> Notes {
    let used = |n: &wire::Node| {
        if n.tag == 48 {
            items.sorts[n.a as usize]
        } else {
            (n.tag == 13).then_some(n.a)
        }
    };
    let mut all = Vec::from_iter(p.nodes.iter().filter_map(used));
    all.sort_unstable();
    all.dedup();
    let below = match p.body {
        Body::Def(_, 3, ..) => advice::cof::entailed(a, kid(row, 0)),
        _ => None,
    };
    Notes(rank(p, frame), all, below)
}

fn learn(t: &Table, key: u64, rank: Option<u128>, mut used: Vec<u64>) {
    let (table, id) = ((key % 6) as usize, key / 6);
    if let Some(rank) = rank {
        t.m.adv
            .door
            .ranks
            .at(id)
            .iter()
            .zip([rank >> 64, rank])
            .for_each(|(half, n)| half.store(n as u64, Relaxed));
    }
    if !used.is_empty() {
        used.splice(..0, uses(&t.items, table, id).iter().copied());
        t.items.uses.set(table, id, used.into());
    }
}

fn uses(items: &Items, table: usize, id: u64) -> &[u64] {
    items.uses.get(table, id).map_or(&[], |all| all)
}

/// Gives a new hand's advice what the session shares.
pub fn join(a: &mut Advice, t: &Table) -> Items {
    (a.cof.symbols, a.door.ranks) = (t.m.adv.cof.symbols.clone(), t.m.adv.door.ranks.clone());
    t.items.share()
}

fn rank(p: &Part, frame: &[u8]) -> Option<u128> {
    let Body::Def(at, kind, ..) = p.body else {
        return None;
    };
    let bytes = &frame[at..=at + frame[at..].iter().position(|&b| b < 128)?];
    // (a seal that is open is looked through first)
    Some(if kind == 2 {
        u128::MAX
    } else {
        bytes
            .iter()
            .rev()
            .fold(0, |n, &b| n << 7 | u128::from(b & 127))
    })
}

/// The table and id of each item that the nodes name.
pub fn named(p: &Part) -> impl Iterator<Item = (u64, u64)> + '_ {
    p.nodes
        .iter()
        .filter(|n| n.a < 1 << 31)
        .filter_map(|n| match n.tag {
            1 | 49 => Some((0, n.a)),
            11..=14 => Some((1, n.a)),
            15 => Some((2, n.a)),
            _ => None,
        })
}

pub fn note_mentions(a: &mut Advice, p: &Part) {
    if !p.trusted {
        let own = matches!(p.body, Body::Data(..)).then_some((1, p.id));
        named(p)
            .filter(|&it| Some(it) != own)
            .for_each(|(table, id)| a.door.note(table, id, INTERFACE));
    }
}

/// For `admit::commit`. Refuses what that would not take: an id that is taken, or a gift that closes a circle.
pub fn heights(t: &Table, p: &Part, named: &[T]) -> Res<Vec<u64>> {
    t.items.takes(p)?;
    let of = |key| stored(&t.session.order, key);
    match p.body {
        Body::Gift(_) | Body::NoGift => {}
        Body::Judge(..) => return Ok(Vec::new()),
        _ => {
            return want(tag(stored(&t.session.g.pages, key_of(p))) == NONE, INTERNAL)
                .map(|()| vec![(t.log.len() as u64 + 64) << 26]);
        }
    }
    // the highest first, so that all who name an item have their new heights before it gets its own
    let (mut work, mut new, mut all) = (BinaryHeap::new(), HashMap::new(), Vec::new());
    let sorts = t.items.sorts.into_iter().flatten().map(|id| key(DATA, id));
    let (mut names, mut above) = (
        Vec::from_iter(named.iter().map(|&k| aux(k)).chain(sorts)),
        aux(of(key_of(p))),
    );
    loop {
        for k in names.drain(..).filter(|&k| aux(of(k)) >= above) {
            want(k != key_of(p), UNKNOWN_DEFINITION)?;
            let height = new
                .entry(k)
                .or_insert_with(|| (work.push((aux(of(k)), k)), above).1);
            *height = (above - 1).min(*height);
        }
        let Some((_, k)) = work.pop() else { break };
        above = new[&k];
        all.extend([above, k]);
        names.extend((0..len(of(k))).map(|i| aux(kid(of(k), i))));
    }
    all.reverse();
    Ok(all)
}

pub fn enter(t: &mut Table, p: &Part, Notes(rank, used, below): Notes) -> Res {
    if let Body::Def(_, 3, ..) = p.body {
        advice::cof::install(&mut t.m.adv, p.id, below.ok_or(INVALID_SEAL)?);
    }
    learn(t, key_of(p), rank, used);
    t.items.add(p);
    t.items.trusted += usize::from(p.trusted);
    Ok(())
}

/// The steps that reading a part may take (wire.md), from those of its frame.
pub fn steps_of_reading(steps: u64) -> u64 {
    steps.max(1 << 25)
}

pub fn begin_reading(a: &mut Advice, steps: u64) {
    // (64 times, since a unit of the loader's work is much cheaper than one of a task's)
    (a.spent, a.most) = (0, steps.saturating_mul(64 * A_STEP));
}

pub fn begin_task(hand: &mut Hand, p: &Part) {
    let a = &mut hand.m.adv;
    advice::begin_task(a);
    // (a binding is checked here, where antt-judge spends nothing on it)
    let bind = matches!(p.body, Body::BindSort(_) | Body::BindOp(..));
    a.most = hand.limits[0]
        .saturating_mul(A_STEP)
        .max(if bind { 1 << 30 } else { 0 });
    a.door.first.clear();
