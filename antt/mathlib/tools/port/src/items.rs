// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The closure of items from roots.
use crate::env::*;
use crate::level::*;
use crate::term::*;
use crate::util::*;
use std::sync::{Condvar, Mutex};


/// What an item uses, and what comes with it (the rest of its block).
fn step(cx: &mut Cx, i: ItemId, shut: bool) -> (Vec<ItemId>, Vec<ItemId>) {
    let (c, z) = item_mask(i);
    let d = decl(c);
    let ls = own_levels(cx, i);
    let (mut raws, mut with, mut own) = (vec![(d.ty, c)], vec![], vec![c]);
    match &d.kind {
        Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => if !shut { raws.push((*v, c)) },
        Kind::Ind(_) => {
            own = block(c);
            raws = own.iter().map(|&m| (decl(m).ty, m)).collect();
            with = own.iter().map(|&m| item(m, z)).collect();
        }
        _ => {}
    }
    let mut deps = Set::default();
    let mut seen = Set::default();
    for (e, m) in raws {
        for (k, l) in uses(cx, e, &decl(m).levels, &ls).0 {
            if own.contains(&k) || !seen.insert((k, l)) { continue }
            if let Ok(u) = attempt(|| resolve(cx, k, l)) { deps.insert(u.item); }
        }
    }
    (deps.into_iter().collect(), with)
}

/// The items that the roots reach, each after what it uses. shut: the item's value is not translated (the base has it by hand).
pub fn closure_of(roots: &[ItemId], threads: usize, shut: &(dyn Fn(ItemId) -> bool + Sync)) -> Vec<ItemId> {
    struct Q { todo: Vec<ItemId>, seen: Set<ItemId>, busy: usize, deps: Map<ItemId, Vec<ItemId>> }
    let seen: Set<ItemId> = roots.iter().copied().collect();
    let q = Mutex::new(Q { todo: seen.iter().copied().collect(), seen, busy: 0, deps: Map::default() });
    let cv = Condvar::new();
    parallel(threads, threads, || (), |_, _| {
        let mut cx = Cx::default();
        loop {
            let batch = {
