










                                        "the checker ADMITTED pool item {i}, which the list does not hold"
                                    "absurd : (B : Type 0) -> B = #{} ADMITTED as #{}",
                                    &mut tally.violations,
                                    ),
                                    format!(
                                    target.0, a.0
                                &mut tally.violations,
                                ),
                                );
                                format!(
                                say(
                            "a REFUSED begin_checking changed the tables".into(),
                            "definition #{k} is named {:?} but that name finds {:?}",
                            "definition #{k} named {:?} is INSTALLED but no listed item was prepared under that id and name",
                            "record #{k} is named {name:?} but that name finds {:?}",
                            "record #{k} named {name:?} is INSTALLED but no listed item was prepared under that id and name"
                            "THE RIGHT LIST (the fresh items as prepared) was refused".into(),
                            "THE RIGHT LIST did not go through: finish ok {}, every fresh item admitted {}, all installed {}",
                            "{}{}",
                            &mut tally.violations,
                            &mut tally.violations,
                            );
                            *tally.unworded.entry(key).or_default() += 1;
                            *tally.words.entry(key).or_default() += 1;
                            admitted_by_worker.push(i);
                            all_fresh_admitted,
                            all_installed
                            def.name
                            def.name,
                            fin.is_ok(),
                            g.add_definition("absurd", &[], abs_ty, abs_body)
                            g.lookup(&def.name)
                            g.lookup_data(&name)
                            ident[i].1,
                            if i < stale.len() { "(stale)" } else { "" }
                            if k >= listed_n {
                            say(
                            }
                        && !used.contains(&i)
                        && !used.contains(&i)
                        && ident[i].1 == *def.name
                        && ident[i].1 == name
                        &mut tally.violations,
                        &mut tally.violations,
                        &mut tally.violations,
                        &mut tally.violations,
                        &mut tally.violations,
                        &mut tally.violations,
                        &mut tally.violations,
                        ))
                        ),
                        ),
                        ),
                        ),
                        ),
                        );
                        );
                        *tally.unworded.entry(key).or_default() += 1;
                        *tally.words.entry(key).or_default() += 1;
                        .collect::<Vec<_>>()
                        .collect::<Vec<_>>()
                        .iter()
                        .join(", ")
                        .map(|&i| format!(
                        .map(|(r, n)| format!("{n}={r:?}"))
                        format!(
                        format!(
                        format!(
                        format!(
                        format!(
                        format!("the id of the stale {name:?}, {stale_id:?}, WAS ISSUED AGAIN"),
                        format!("the name {n:?} names a definition AND a record or sort"),
                        if let Ok(Ok(a)) = catch_unwind(AssertUnwindSafe(|| {
                        if o.verdict.is_ok() {
                        if unworded(&w) {
                        let abs_body = g.terms().add(Tm::Def(target, nl));
                        let abs_ty = g.terms().add(Tm::Pi(b, dom, cod));
                        let b = g.terms().name("B");
                        let cod = g.terms().add(Tm::Var(Ix(0)));
                        let dom = ty(g.terms(), 0);
                        let key: String = w.chars().take(90).collect();
                        let nl = g.terms().level_args(&[]);
                        let target = antt_terms::syntax::DefId(d.0 - 1);
                        let w = words(&*p);
                        say(
                        say(
                        v.push(i);
                        }
                        }
                        }
                        } else {
                        })) {
                    "[{scn}] list {:?} (pool {:?}): {what}",
                    "finish_checking: {}",
                    "{:?} = [{}]",
                    && let ItemRef::Def(d) = ident[j].0
                    (p.item(), p.names()[0].to_string())
                    ),
                    ),
                    );
                    );
                    );
                    );
                    );
                    *tally.unworded.entry(key).or_default() += 1;
                    *tally.words.entry(key).or_default() += 1;
                    boundary: vec![],
                    checking.worker(StackBudget::UNLIMITED).check(item)
                    continue;
                    continue;
                    dims: vec![],
                    Err(p) => {
                    fields: vec![],
                    fin.is_ok() && ((all_fresh_admitted && all_installed) || clash);
                    ident
                    ident[i].0 == ItemRef::Def(antt_terms::syntax::DefId(k as u32))
                    if !v.contains(&i) {
                    if list == right {
                    if tables(&g) != before {
                    if unworded(&w) {
                    indices: vec![],
                    let key: String = w.chars().take(90).collect();
                    let mut m = l.clone();
                    let mut ns: Vec<&str> = fresh.iter().map(|s| s.name).collect();
                    let p = p.as_ref().unwrap();
                    let w = words(&*p);
                    list,
                    list,
                    list.iter()
                    list.iter().map(|&i| pool[i].as_ref().unwrap()).collect();
                    m.push(i);
                    matches!(g.lookup_data(&name), Some(DataName::Record(r)) if r.0 as usize == k);
                    matches!(ident[i].0, ItemRef::Record(r) if r.0 as usize == k)
                    name: format!("mk-{}", s.name),
                    name: s.name.into(),
                    next.push(m);
                    no_levels,
                    None => say(
                    None => say(
                    None => say(&mut tally.violations, format!("data declaration #{k} is INSTALLED but no listed item was prepared under that id with a sort name that finds it")),
                    ns.sort();
                    ns.windows(2).any(|w| w[0] == w[1])
                    Ok(o) => {
                    order.push(i);
                    order.push(i);
                    prev_def = Some(d);
                    prev_def = Some(d);
                    prev_def.expect("a definition before it"),
                    say(
                    say(
                    say(
                    say(
                    say(
                    Some(&i) => used.push(i),
                    Some(&i) => used.push(i),
                    Some(&i) => used.push(i),
                    sort: 0,
                    tally.refused_at_begin += 1;
                    target_indices: vec![],
                    w.chars().take(80).collect::<String>()
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                "    ACCEPTED lists that hold an item kept from before abandon_prepared ({}): {}",
                (lengths, g.item_refs().collect::<Vec<_>>())
                ))
                ));
                ));
                );
                .collect();
                .collect();
                .copied()
                .filter(|&i| matches!(ident[i].0, ItemRef::Data(_)))
                .iter()
                .iter()
                .map(|p| {
                // u : <the previous definition, a name for Type 1> = (A : Type 0) -> A
                catch_unwind(AssertUnwindSafe(|| g.begin_checking(&refs)))
                cons: vec![ConSig {
                Err(p) => {
                fields: vec![],
                for &i in &list {
                for i in 0..pool_n {
                g.abandon_prepared();
                if !found {
                if !order.contains(&i) {
                if !order.contains(&i) {
                if !tally.right_list_ok {
                if g.lookup(&def.name).map(|d| d.0 as usize) != Some(k) {
                if g.lookup(n).is_some() && g.lookup_data(n).is_some() {
                if ident[stale.len()..].iter().any(|(id, _)| id == stale_id) {
                if let ItemRef::Def(d) = p.item() {
                if let ItemRef::Def(d) = p.item() {
                if s.kind == K::DepOnPrevDef
                if unworded(&w) {
                let (t, b) = (ty(g.terms(), 2), ty(g.terms(), 1));
                let (t, b) = (ty(g.terms(), lvl + 1), ty(g.terms(), lvl));
                let a = g.terms().name("A");
                let all_fresh_admitted = right.iter().all(|i| admitted_by_worker.contains(i));
                let all_installed = matches!(&fin, Ok(n) if *n == right.len());
                let clash = {
                let cod = g.terms().add(Tm::Var(Ix(0)));
                let dom = ty(g.terms(), 0);
                let found =
                let item = pool[i].take().unwrap();
                let key: String = format!(
                let lengths = (g.defs().len(), g.datas().len(), g.records().len());
                let mut v = vec![];
                let name = record.name.to_string();
                let no_levels = g.terms().level_args(&[]);
                let o = catch_unwind(AssertUnwindSafe(|| {
                let p = prepare(&mut g, *s, prev_def, 2 * (stale.len() + i) as u32 + 1);
                let p = prepare(&mut g, *s, prev_def, 2 * i as u32 + 1);
                let refs: Vec<&PreparedItem> =
                let Some(def) = g.defs().get(k) else { continue };
                let Some(record) = g.records().get(k) else {
                let u_body = g.terms().add(Tm::Pi(a, dom, cod));
                let u_ty = g.terms().add(Tm::Def(
                let w = words(&**p);
                level: Level::constant(0),
                level: Level::constant(0),
                level_names: vec![],
                level_names: vec![],
                match listed.iter().find(|&&i| {
                match listed.iter().find(|&&i| {
                match listed_datas.iter().find(|&&i| matches!(ident[i].0, ItemRef::Data(x) if x.0 as usize == k) && matches!(g.lookup_data(&ident[i].1), Some(DataName::Sort(s)) if s.data.0 as usize == k) && !used.contains(&i)) {
                match o {
                name: s.name.into(),
                Ok(c) => c,
                params: vec![],
                params: vec![],
                pool.push(Some(p));
                pool.push(Some(p));
                PreparedItem::Def(g.prepare_definition(s.name, &[], t, b))
                PreparedItem::Def(g.prepare_definition(s.name, &[], t, b))
                PreparedItem::Def(g.prepare_definition(s.name, &[], u_ty, u_body))
                sorts: vec![SortSig {
                t.accepted_with_stale.join("; ")
                t.accepted_with_stale.len(),
                tally.accepted_with_stale.push(format!(
                tally.right_list_ok =
                v
                v.push(format!(
                {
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
                } else {
                })
                }) {
                }) {
                }));
                };
                };
                }],
                }],
            "[{name}]: {} lists: {} refused at begin_checking, {} accepted; the right list went through: {}; VIOLATIONS: {}",
            "a definition typed by the one before it",
            "a definition typed by the one before it, no stale item",
            "a stale data declaration and a fresh one",
            "a stale definition of a fresh record's name",
            "a stale item and a fresh one of ONE name and kind",
            "already borrowed",
            "attempt to add",
            "attempt to subtract",
            "index out of bounds",
            "one name for a definition and a record",
            "Option::unwrap",
            "Reader::get",
            "RefCell",
            "slice index",
            "stale items before fresh ones of their kinds",
            "three kinds, no stale item",
            "Writer::get",
            );
            // ---- the invariants ----
            // t : Type 2 = Type 1, so that (A : Type 0) -> A inhabits it
            // the dependent item: if a DepOnPrevDef item is installed, absurd through the definition it was prepared against must be refused
            // the listed items, once each, in the order they were PREPARED (a scheduler checks in dependency order whatever the list's order), then every item NOT listed
            // the tables' lengths and the ids that hold an item
            // what each pool item IS: its kind's id and its first name
            3,
            3,
            3,
            3,
            3,
            4,
            4,
            4,
            accepted: 0,
            accepted_with_stale: vec![],
            for &i in &list {
            for (_, n) in &ident {
            for (i, s) in fresh.iter().enumerate() {
            for (i, s) in stale.iter().enumerate() {
            for (j, s) in stale.iter().chain(fresh.iter()).enumerate() {
            for (k, &i) in order.iter().enumerate() {
            for (stale_id, name) in &ident[..stale.len()] {
            for i in 0..pool_n {
            for k in (base.1..g.datas().len()).filter(|&k| g.datas().get(k).is_some()) {
            for k in base.0..g.defs().len() {
            for k in base.2..g.records().len() {
            for l in &frontier {
            frontier = next;
            if !stale.is_empty() {
            if let Err(p) = &fin {
            if list == right {
            if list.iter().any(|&i| i < stale.len()) {
            K::Data => PreparedItem::Data(g.prepare_data(DataSig {
            K::Def => {
            K::DefOfType1 => {
            K::DepOnPrevDef => {
            K::Rec => PreparedItem::Record(g.prepare_record(&RecordSig {
            let base = (g.defs().len(), g.datas().len(), g.records().len());
            let before = tables(&g);
            let begun = {
            let checking = match begun {
            let fin = catch_unwind(AssertUnwindSafe(|| g.finish_checking(checking)));
            let ident: Vec<(ItemRef, String)> = pool
            let listed: Vec<usize> = {
            let listed_datas: Vec<usize> = listed
            let listed_n = order.len();
            let mut admitted_by_worker: Vec<usize> = vec![];
            let mut g = globals();
            let mut next = vec![];
            let mut order: Vec<usize> = vec![];
            let mut pool: Vec<Option<PreparedItem>> = vec![];
            let mut prev_def = None;
            let mut used: Vec<usize> = vec![];
            let say = |v: &mut Vec<String>, what: String| {
            let tables = |g: &Globals| {
            lists.extend(next.iter().cloned());
            lists.push(right.clone());
            lists: 0,
            order.sort();
            prev_def = None;
            println!(
            println!("    UNWORDED refusal x{n}: {w}");
            println!("    VIOLATION: {v}");
            println!("    worded refusal x{n}: {w}");
            refused_at_begin: 0,
            right_list_ok: false,
            t.accepted,
            t.lists,
            t.refused_at_begin,
            t.right_list_ok,
            t.violations.len()
            tally.accepted += 1;
            tally.lists += 1;
            unworded: BTreeMap::new(),
            vec![],
            vec![],
            vec![],
            vec![d("a"), d("x")],
            vec![d("c"), r("c"), d("e")],
            vec![d("c")],
            vec![d("f0"), r("f1"), d("f2")],
            vec![d("f0"), r("f1"), x("f2"), d("f3")],
            vec![d("s0"), r("s1")],
            vec![d("s0")],
            vec![d("x")],
            vec![r("c"), d("e")],
            vec![t1("t"), u("u"), d("v")],
            vec![t1("t"), u("u"), r("r")],
            vec![x("F"), d("f")],
            vec![x("S")],
            violations: vec![],
            words: BTreeMap::new(),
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
            })),
            })),
            };
            };
            };
            };
            };
        "the right list goes through in every pool"
        "{bad} violation(s) of 'exactly the listed items, once each, under their own ids and names, or a refusal'"
        "{stale_taken} accepted list(s) hold an item kept from before abandon_prepared"
        "{unworded} refusal(s) that do not name the misuse (a bounds panic or the like)"
        (
        (
        (
        (
        (
        (
        (
        (
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        .any(|p| w.contains(p))
        .cloned()
        .iter()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "(a panic without words)".into())
        // every sequence over the pool's indices of length 0..=max_len
        [
        ]
        antt_terms::StackBudget::UNLIMITED,
        bad += t.violations.len();
        bad, 0,
        Data,
        Def,
        DefOfType1,
        DepOnPrevDef,
        for (w, n) in &t.unworded {
        for (w, n) in &t.words {
        for _ in 0..max_len {
        for list in lists {
        for v in t.violations.iter().take(12) {
        g: &mut Globals,
        if !lists.contains(&right) {
        if !t.accepted_with_stale.is_empty() {
        kind: K::Data,
        kind: K::Def,
        kind: K::DefOfType1,
        kind: K::DepOnPrevDef,
        kind: K::Rec,
        let mut frontier: Vec<Vec<usize>> = vec![vec![]];
        let mut lists: Vec<Vec<usize>> = vec![vec![]];
        let mut tally = Tally {
        let pool_n = stale.len() + fresh.len();
        let right: Vec<usize> = (stale.len()..pool_n).collect();
        let t = run(name, stale, fresh, *max_len);
        lvl: u32,
        match s.kind {
        name: n,
        name: n,
        name: n,
        name: n,
        name: n,
        prev_def: Option<antt_terms::syntax::DefId>,
        println!(
        pub accepted: usize,
        pub accepted_with_stale: Vec<String>,
        pub kind: K,
        pub lists: usize,
        pub name: &'static str,
        pub refused_at_begin: usize,
        pub right_list_ok: bool,
        pub unworded: BTreeMap<String, usize>,
        pub violations: Vec<String>,
        pub words: BTreeMap<String, usize>,
        Rec,
        right_lists += usize::from(t.right_list_ok);
        right_lists,
        s: Spec,
        scenarios.len(),
        stale_taken += t.accepted_with_stale.len();
        stale_taken, 0,
        std::panic::resume_unwind(p);
        tally
        unworded += t.unworded.values().sum::<usize>();
        unworded, 0,
        }
        }
        }
        }
        }
        }
        }
        }
        };
    #[derive(Clone, Copy, Debug)]
    #[derive(Clone, Copy, PartialEq, Debug)]
    ) -> PreparedItem {
    )))
    );
    );
    );
    );
    // (every refused list is a caught panic: keep their 1,600 messages out of the test's output)
    ];
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    fn prepare(
    fn unworded(w: &str) -> bool {
    for (name, stale, fresh, max_len) in &scenarios {
    if let Err(p) = outcome {
    judged(Globals::with_limits(Limits::on(
    let (mut bad, mut unworded, mut stale_taken, mut right_lists) = (0, 0, 0, 0);
    let d = |n| Spec {
    let hook = std::panic::take_hook();
    let outcome = catch_unwind(every_list_body);
    let r = |n| Spec {
    let scenarios: Vec<(&str, Vec<Spec>, Vec<Spec>, usize)> = vec![
    let t1 = |n| Spec {
    let u = |n| Spec {
    let x = |n| Spec {
    p.downcast_ref::<String>()
    pub enum K {
    pub fn run(scn: &str, stale: &[Spec], fresh: &[Spec], max_len: usize) -> Tally {
    pub struct Spec {
    pub struct Tally {
    std::panic::set_hook(Box::new(|_| {}));
    std::panic::set_hook(hook);
    ts.add(Tm::Type(ts.level(Level::constant(l))))
    use antt_terms::data::{ConSig, DataSig, SortSig};
    use antt_terms::globals::{DataName, ItemRef};
    use antt_terms::record::RecordSig;
    use antt_terms::syntax::Ix;
    use every_list::{K, Spec, run};
    use std::collections::BTreeMap;
    use super::*;
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
    };
#[allow(dead_code)]
#[path = "common/judged.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `(B : Type 0) → B` in release builds:
//! and a record or sort; `absurd` is never admitted; the one right list (the fresh items in the
//! every listed item was shown to the load's checker (and every item NOT listed as well) and the
//! EVERY SHORT LIST a caller can hand to `Globals::begin_checking`, over small pools of prepared
//! Guards against a misordered list that admits
//! issued once); and no refusal is a bare bounds panic.
//! items of all three kinds, fresh and stale (kept from before `abandon_prepared`), under one
//! load finished, NOTHING BUT listed items is installed, each at most once, each under the id and
//! name and under several: permutations, omissions, duplicates. An integration test, so it sees
//! name it was prepared with, every name finds its own item, and no name names both a definition
//! order prepared) goes through and installs all its items (up to the first clash, where two of
//! pools. Its 1,663 sessions take about three seconds in the test profile.
//! run against a kernel that does it finds every list accepted and violations in seven of its eight
//! session: either `begin_checking` refuses it (a panic whose words name the misuse), or, after
//! the PUBLIC interface only, as a program that links the crate does. For each list, in a fresh
//! them share a name); no stale item is taken, and no fresh item has a stale item's id (an id is
fn every_list_body() {
fn every_list_over_a_small_pool_is_refused_or_installs_only_its_items() {
fn globals() -> Globals {
fn ty(ts: &Terms, l: u32) -> TmId {
fn words(p: &(dyn std::any::Any + Send)) -> String {
mod every_list {
mod judged;
use antt_terms::globals::{Globals, PreparedItem};
use antt_terms::level::Level;
use antt_terms::StackBudget;
use antt_terms::store::Limits;
use antt_terms::syntax::{Terms, Tm, TmId};
use antt_text::door;
use judged::judged;
use std::panic::{AssertUnwindSafe, catch_unwind};
}
}
}
}
}
}
