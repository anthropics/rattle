// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! EVERY SHORT LIST a caller can hand to `Globals::begin_checking`, over small pools of prepared
//! items of all three kinds, fresh and stale (kept from before `abandon_prepared`), under one
//! name and under several: permutations, omissions, duplicates. An integration test, so it sees
//! the PUBLIC interface only, as a program that links the crate does. For each list, in a fresh
//! session: either `begin_checking` refuses it (a panic whose words name the misuse), or, after
//! every listed item was shown to the load's checker (and every item NOT listed as well) and the
//! load finished, NOTHING BUT listed items is installed, each at most once, each under the id and
//! name it was prepared with, every name finds its own item, and no name names both a definition
//! and a record or sort; `absurd` is never admitted; the one right list (the fresh items in the
//! order prepared) goes through and installs all its items (up to the first clash, where two of
//! them share a name); no stale item is taken, and no fresh item has a stale item's id (an id is
//! issued once); and no refusal is a bare bounds panic.
//! Guards against a misordered list that admits
//! `(B : Type 0) → B` in release builds:
//! run against a kernel that does it finds every list accepted and violations in seven of its eight
//! pools. Its 1,663 sessions take about three seconds in the test profile.
#[allow(dead_code)]
#[path = "common/judged.rs"]
mod judged;

use antt_terms::StackBudget;
use antt_terms::globals::{Globals, PreparedItem};
use antt_terms::level::Level;
use antt_terms::store::Limits;
use antt_terms::syntax::{Terms, Tm, TmId};
use antt_text::door;
use judged::judged;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn globals() -> Globals {
    judged(Globals::with_limits(Limits::on(
        antt_terms::StackBudget::UNLIMITED,
    )))
}
fn ty(ts: &Terms, l: u32) -> TmId {
    ts.add(Tm::Type(ts.level(Level::constant(l))))
}
fn words(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "(a panic without words)".into())
}

mod every_list {
    use super::*;
    use antt_terms::data::{ConSig, DataSig, SortSig};
    use antt_terms::globals::{DataName, ItemRef};
    use antt_terms::record::RecordSig;
    use antt_terms::syntax::Ix;
    use std::collections::BTreeMap;

    #[derive(Clone, Copy, PartialEq, Debug)]
    pub enum K {
        Def,
        DefOfType1,
        Rec,
        Data,
        DepOnPrevDef,
    }
    #[derive(Clone, Copy, Debug)]
    pub struct Spec {
        pub kind: K,
        pub name: &'static str,
    }

    fn prepare(
        g: &mut Globals,
        s: Spec,
        prev_def: Option<antt_terms::syntax::DefId>,
        lvl: u32,
    ) -> PreparedItem {
        match s.kind {
            K::Def => {
                let (t, b) = (ty(g.terms(), lvl + 1), ty(g.terms(), lvl));
                PreparedItem::Def(g.prepare_definition(s.name, &[], t, b))
            }
            // t : Type 2 = Type 1, so that (A : Type 0) -> A inhabits it
            K::DefOfType1 => {
                let (t, b) = (ty(g.terms(), 2), ty(g.terms(), 1));
                PreparedItem::Def(g.prepare_definition(s.name, &[], t, b))
            }
            K::DepOnPrevDef => {
                // u : <the previous definition, a name for Type 1> = (A : Type 0) -> A
                let no_levels = g.terms().level_args(&[]);
                let u_ty = g.terms().add(Tm::Def(
                    prev_def.expect("a definition before it"),
                    no_levels,
                ));
                let a = g.terms().name("A");
                let dom = ty(g.terms(), 0);
                let cod = g.terms().add(Tm::Var(Ix(0)));
                let u_body = g.terms().add(Tm::Pi(a, dom, cod));
                PreparedItem::Def(g.prepare_definition(s.name, &[], u_ty, u_body))
            }
            K::Rec => PreparedItem::Record(g.prepare_record(&RecordSig {
                name: s.name.into(),
                level_names: vec![],
                level: Level::constant(0),
                params: vec![],
                fields: vec![],
            })),
            K::Data => PreparedItem::Data(g.prepare_data(DataSig {
                level_names: vec![],
                level: Level::constant(0),
                params: vec![],
                sorts: vec![SortSig {
                    name: s.name.into(),
                    indices: vec![],
                }],
                cons: vec![ConSig {
                    name: format!("mk-{}", s.name),
                    fields: vec![],
                    sort: 0,
                    target_indices: vec![],
                    dims: vec![],
                    boundary: vec![],
                }],
            })),
        }
    }

    fn unworded(w: &str) -> bool {
        [
            "index out of bounds",
            "Writer::get",
            "Reader::get",
            "Option::unwrap",
            "attempt to subtract",
            "attempt to add",
            "slice index",
            "RefCell",
            "already borrowed",
        ]
        .iter()
        .any(|p| w.contains(p))
    }

    pub struct Tally {
        pub lists: usize,
        pub refused_at_begin: usize,
        pub accepted: usize,
        pub violations: Vec<String>,
        pub words: BTreeMap<String, usize>,
        pub unworded: BTreeMap<String, usize>,
        pub right_list_ok: bool,
        pub accepted_with_stale: Vec<String>,
    }

    pub fn run(scn: &str, stale: &[Spec], fresh: &[Spec], max_len: usize) -> Tally {
        let pool_n = stale.len() + fresh.len();
        let mut tally = Tally {
            lists: 0,
            refused_at_begin: 0,
            accepted: 0,
            violations: vec![],
            words: BTreeMap::new(),
            unworded: BTreeMap::new(),
            right_list_ok: false,
            accepted_with_stale: vec![],
        };
        let right: Vec<usize> = (stale.len()..pool_n).collect();
        // every sequence over the pool's indices of length 0..=max_len
        let mut lists: Vec<Vec<usize>> = vec![vec![]];
        let mut frontier: Vec<Vec<usize>> = vec![vec![]];
        for _ in 0..max_len {
            let mut next = vec![];
            for l in &frontier {
                for i in 0..pool_n {
                    let mut m = l.clone();
                    m.push(i);
                    next.push(m);
                }
            }
            lists.extend(next.iter().cloned());
            frontier = next;
        }
        if !lists.contains(&right) {
            lists.push(right.clone());
        }
        for list in lists {
            tally.lists += 1;
            let mut g = globals();
            let base = (g.defs().len(), g.datas().len(), g.records().len());
            let mut pool: Vec<Option<PreparedItem>> = vec![];
            let mut prev_def = None;
            for (i, s) in stale.iter().enumerate() {
                let p = prepare(&mut g, *s, prev_def, 2 * i as u32 + 1);
                if let ItemRef::Def(d) = p.item() {
                    prev_def = Some(d);
                }
                pool.push(Some(p));
            }
            if !stale.is_empty() {
                g.abandon_prepared();
            }
            prev_def = None;
            for (i, s) in fresh.iter().enumerate() {
                let p = prepare(&mut g, *s, prev_def, 2 * (stale.len() + i) as u32 + 1);
                if let ItemRef::Def(d) = p.item() {
                    prev_def = Some(d);
                }
                pool.push(Some(p));
            }
            // what each pool item IS: its kind's id and its first name
            let ident: Vec<(ItemRef, String)> = pool
                .iter()
                .map(|p| {
                    let p = p.as_ref().unwrap();
                    (p.item(), p.names()[0].to_string())
                })
                .collect();
            let say = |v: &mut Vec<String>, what: String| {
                v.push(format!(
                    "[{scn}] list {:?} (pool {:?}): {what}",
                    list,
                    ident
                        .iter()
                        .map(|(r, n)| format!("{n}={r:?}"))
                        .collect::<Vec<_>>()
                ))
            };
            for (stale_id, name) in &ident[..stale.len()] {
                if ident[stale.len()..].iter().any(|(id, _)| id == stale_id) {
                    say(
                        &mut tally.violations,
                        format!("the id of the stale {name:?}, {stale_id:?}, WAS ISSUED AGAIN"),
                    );
                }
            }
            // the tables' lengths and the ids that hold an item
            let tables = |g: &Globals| {
                let lengths = (g.defs().len(), g.datas().len(), g.records().len());
                (lengths, g.item_refs().collect::<Vec<_>>())
            };
            let before = tables(&g);
            let begun = {
                let refs: Vec<&PreparedItem> =
                    list.iter().map(|&i| pool[i].as_ref().unwrap()).collect();
                catch_unwind(AssertUnwindSafe(|| g.begin_checking(&refs)))
            };
            let checking = match begun {
                Err(p) => {
                    tally.refused_at_begin += 1;
                    let w = words(&*p);
                    let key: String = w.chars().take(90).collect();
                    if unworded(&w) {
                        *tally.unworded.entry(key).or_default() += 1;
                    } else {
                        *tally.words.entry(key).or_default() += 1;
                    }
                    if tables(&g) != before {
                        say(
                            &mut tally.violations,
                            "a REFUSED begin_checking changed the tables".into(),
                        );
                    }
                    if list == right {
                        say(
                            &mut tally.violations,
                            "THE RIGHT LIST (the fresh items as prepared) was refused".into(),
                        );
                    }
                    continue;
                }
                Ok(c) => c,
            };
            tally.accepted += 1;
            if list.iter().any(|&i| i < stale.len()) {
                tally.accepted_with_stale.push(format!(
                    "{:?} = [{}]",
                    list,
                    list.iter()
                        .map(|&i| format!(
                            "{}{}",
                            ident[i].1,
                            if i < stale.len() { "(stale)" } else { "" }
                        ))
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            // the listed items, once each, in the order they were PREPARED (a scheduler checks in dependency order whatever the list's order), then every item NOT listed
            let mut order: Vec<usize> = vec![];
            for &i in &list {
                if !order.contains(&i) {
                    order.push(i);
                }
            }
            order.sort();
            let listed_n = order.len();
            for i in 0..pool_n {
                if !order.contains(&i) {
                    order.push(i);
                }
            }
            let mut admitted_by_worker: Vec<usize> = vec![];
            for (k, &i) in order.iter().enumerate() {
                let item = pool[i].take().unwrap();
                let o = catch_unwind(AssertUnwindSafe(|| {
                    checking.worker(StackBudget::UNLIMITED).check(item)
                }));
                match o {
                    Ok(o) => {
                        if o.verdict.is_ok() {
                            admitted_by_worker.push(i);
