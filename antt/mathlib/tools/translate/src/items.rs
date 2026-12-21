



                done.push((i, attempt(|| uses_of(&mut cx, i, by_hand(i))).unwrap_or_default()));
                for &k in deps.iter().chain(&with) { if g.seen.insert(k) { g.todo.push(k) } }
                g.busy += 1;
                g.out.deps.insert(i, deps);
                g.todo.split_off(at)
                if cx.nodes.len() > 4_000_000 { cx = Cx::default() }
                if g.todo.is_empty() { cv.notify_all(); return }
                let at = n - (n / threads).clamp(1, 32);
                let mut g = q.lock().unwrap();
                let n = g.todo.len();
                None => out.order.push(i),
                Some(&d) => { stack.push((i, k + 1)); if seen.insert(d) { stack.push((d, 0)) } }
                while g.todo.is_empty() && g.busy > 0 { g = cv.wait(g).unwrap() }
            cv.notify_all();
            for (i, (deps, with)) in done {
            for i in batch {
            g.busy -= 1;
            if let Ok(u) = attempt(|| resolve(cx, k, l)) { deps.insert(u.item); }
            if own.contains(&k) || !seen.insert((k, l)) { continue }
            let batch = {
            let mut done = vec![];
            let mut g = q.lock().unwrap();
            match out.deps[&i].get(k) {
            own = block(c);
            raws = own.iter().map(|&m| (decl(m).ty, m)).collect();
            with = own.iter().map(|&m| item(m, z)).collect();
            }
            }
            }
            };
        _ => {}
        for (k, l) in cx.uses(e, &decl(m).levels, &ls).0 {
        if !seen.insert(r) { continue }
        Kind::Ind(_) => {
        Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => if !by_hand { raws.push((*v, c)) },
        let mut cx = Cx::default();
        let mut stack = vec![(r, 0)];
        loop {
        while let Some((i, k)) = stack.pop() {
        }
        }
        }
        }
    (deps.into_iter().collect(), with)
    // The dump's order, with each item after what it uses.
    /// Each after what it uses.
    /// The items that each one uses.
    all.sort_by_cached_key(key);
    deps: Map<ItemId, Vec<ItemId>>,
    for (e, m) in raws {
    for (k, &c) in env().modules.iter().flat_map(|m| &m.decls).enumerate() { pos[c as usize] = k as u32 }
    for d in out.deps.values_mut() { d.sort_by_cached_key(key) }
    for r in all {
    let (c, z) = item_mask(i);
    let (mut raws, mut with, mut own) = (vec![(d.ty, c)], vec![], vec![c]);
    let cv = Condvar::new();
    let d = decl(c);
    let key = |i: &ItemId| { let (c, z) = item_mask(*i); (pos[c as usize], c, z) };
    let ls = own_levels(cx, i);
    let mut all: Vec<ItemId> = out.deps.keys().copied().collect();
    let mut deps = Set::default();
    let mut out = q.into_inner().unwrap().out;
    let mut pos = vec![u32::MAX; env().names.len()];
    let mut seen = Set::default();
    let mut seen = Set::default();
    let q = Mutex::new(Queue { todo: seen.iter().copied().collect(), seen, busy: 0, out: Closure::default() });
    let seen: Set<ItemId> = roots.iter().copied().collect();
    match &d.kind {
    out
    parallel(threads, threads, || (), |_, _| {
    pub order: Vec<ItemId>,
    struct Queue { todo: Vec<ItemId>, seen: Set<ItemId>, busy: usize, out: Closure }
    }
    }
    }
    });
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An item is a constant, or its copy with some levels at Prop (level.rs). This step comes before the translation.
//! Finds what is to be translated: all the items that the roots use, directly or not, in a fixed order.
/// by_hand(i) is true if the base has i, so that its value isn't followed. A use that fails to resolve is skipped.
/// The items that i uses, and those that come with it (for an inductive type, its block).
/// TR_THREADS, or the number of processors.
fn uses_of(cx: &mut Cx, i: ItemId, by_hand: bool) -> (Vec<ItemId>, Vec<ItemId>) {
pub fn all_constants() -> Vec<Name> { env().modules.iter().flat_map(|m| m.decls.iter().copied()).collect() }
pub fn closure_of(roots: &[ItemId], threads: usize, by_hand: &(dyn Fn(ItemId) -> bool + Sync)) -> Closure {
pub fn threads() -> usize { std::env::var("TR_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| std::thread::available_parallelism().map_or(8, |n| n.get())) }
pub struct Closure {
use crate::env::*;
use crate::level::*;
use crate::term::*;
use crate::util::*;
use std::sync::{Condvar, Mutex};
}
}
}
