// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds what is to be translated: all the items that the roots use, directly or not, in a fixed order.
//! An item is a constant, or its copy with some levels at Prop (level.rs). This step comes before the translation.
use crate::env::*;
use crate::level::*;
use crate::term::*;
use crate::util::*;
use std::sync::{Condvar, Mutex};

#[derive(Default)]
pub struct Closure {
    /// Each after what it uses.
    pub order: Vec<ItemId>,
    /// The items that each one uses.
    deps: Map<ItemId, Vec<ItemId>>,
}

/// The items that i uses, and those that come with it (for an inductive type, its block).
fn uses_of(cx: &mut Cx, i: ItemId, by_hand: bool) -> (Vec<ItemId>, Vec<ItemId>) {
    let (c, z) = item_mask(i);
    let d = decl(c);
    let ls = own_levels(cx, i);
    let (mut raws, mut with, mut own) = (vec![(d.ty, c)], vec![], vec![c]);
    match &d.kind {
        Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => if !by_hand { raws.push((*v, c)) },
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
        for (k, l) in cx.uses(e, &decl(m).levels, &ls).0 {
            if own.contains(&k) || !seen.insert((k, l)) { continue }
            if let Ok(u) = attempt(|| resolve(cx, k, l)) { deps.insert(u.item); }
        }
    }
    (deps.into_iter().collect(), with)
}

/// by_hand(i) is true if the base has i, so that its value isn't followed. A use that fails to resolve is skipped.
pub fn closure_of(roots: &[ItemId], threads: usize, by_hand: &(dyn Fn(ItemId) -> bool + Sync)) -> Closure {
    struct Queue { todo: Vec<ItemId>, seen: Set<ItemId>, busy: usize, out: Closure }
    let seen: Set<ItemId> = roots.iter().copied().collect();
    let q = Mutex::new(Queue { todo: seen.iter().copied().collect(), seen, busy: 0, out: Closure::default() });
    let cv = Condvar::new();
