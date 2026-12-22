




                done.push((i, attempt(|| step(&mut cx, i, shut(i))).unwrap_or_default()));
                for &k in deps.iter().chain(&with) { if g.seen.insert(k) { g.todo.push(k) } }
                g.busy += 1;
                g.deps.insert(i, deps);
                g.todo.split_off(at)
                if cx.nodes.len() > 4_000_000 { cx = Cx::default() }
                if g.todo.is_empty() { cv.notify_all(); return }
                let at = n - (n / threads).clamp(1, 32);
                let mut g = q.lock().unwrap();
                let n = g.todo.len();
                None => order.push(i),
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
            match deps[&i].get(k) {
            own = block(c);
            raws = own.iter().map(|&m| (decl(m).ty, m)).collect();
            with = own.iter().map(|&m| item(m, z)).collect();
            }
            }
            }
            };
        _ => {}
        for (k, l) in uses(cx, e, &decl(m).levels, &ls).0 {
        if !seen.insert(r) { continue }
        Kind::Ind(_) => {
        Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => if !shut { raws.push((*v, c)) },
        let mut cx = Cx::default();
        let mut stack = vec![(r, 0)];
        loop {
        while let Some((i, k)) = stack.pop() {
        }
        }
        }
        }
    (deps.into_iter().collect(), with)
    // The order: the dump's, with each item after what it uses.
    all.sort_by_cached_key(key);
    for (e, m) in raws {
    for (k, &c) in env().modules.iter().flat_map(|m| &m.decls).enumerate() { pos[c as usize] = k as u32 }
    for d in deps.values_mut() { d.sort_by_cached_key(key) }
    for r in all {
    let (c, z) = item_mask(i);
    let (mut deps, mut order) = (q.into_inner().unwrap().deps, vec![]);
    let (mut raws, mut with, mut own) = (vec![(d.ty, c)], vec![], vec![c]);
    let cv = Condvar::new();
    let d = decl(c);
    let key = |i: &ItemId| { let (c, z) = item_mask(*i); (pos[c as usize], c, z) };
    let ls = own_levels(cx, i);
    let mut all: Vec<ItemId> = deps.keys().copied().collect();
    let mut deps = Set::default();
    let mut pos = vec![u32::MAX; env().names.len()];
    let mut seen = Set::default();
    let mut seen = Set::default();
    let q = Mutex::new(Q { todo: seen.iter().copied().collect(), seen, busy: 0, deps: Map::default() });
    let seen: Set<ItemId> = roots.iter().copied().collect();
    match &d.kind {
    order
    parallel(threads, threads, || (), |_, _| {
    struct Q { todo: Vec<ItemId>, seen: Set<ItemId>, busy: usize, deps: Map<ItemId, Vec<ItemId>> }
    }
    }
    }
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The closure of items from roots.
/// The items that the roots reach, each after what it uses. shut: the item's value is not translated (the base has it by hand).
/// What an item uses, and what comes with it (the rest of its block).
fn step(cx: &mut Cx, i: ItemId, shut: bool) -> (Vec<ItemId>, Vec<ItemId>) {
pub fn all_constants() -> Vec<Name> { env().modules.iter().flat_map(|m| m.decls.iter().copied()).collect() }
pub fn closure_of(roots: &[ItemId], threads: usize, shut: &(dyn Fn(ItemId) -> bool + Sync)) -> Vec<ItemId> {
pub fn threads() -> usize { std::env::var("TR_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| std::thread::available_parallelism().map_or(8, |n| n.get())) }
use crate::env::*;
use crate::level::*;
use crate::term::*;
use crate::util::*;
use std::sync::{Condvar, Mutex};
}
}
