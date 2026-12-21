// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The passes over all items. The first finds what signatures and bodies must unfold, and so which definitions are open everywhere.
//! The second translates. The third drops what isn't used, names closed terms and writes the text. OUT gets one draft for each module (a JSON line for each declaration), fail.tsv and changed.tsv.
use crate::base;
use crate::decl::*;
use crate::env::*;
use crate::items;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::print;
use crate::prune::*;
use crate::tr::*;
use crate::util::*;
use std::io::Write;
use std::sync::{Mutex, OnceLock};

/// The module of each public name of the base.
fn scan_base(dir: &std::path::Path, module: &str, m: &mut Map<String, String>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let (p, n) = (e.path(), e.file_name().to_string_lossy().to_string());
        if p.is_dir() { scan_base(&p, &format!("{module}.{n}"), m); continue }
        let Some(n) = n.strip_suffix(".antt") else { continue };
        let here = format!("{module}.{n}");
        for l in std::fs::read_to_string(&p).unwrap().lines() {
            let w: Vec<&str> = l.split_whitespace().collect();
            let Some(k) = w.iter().take(4).position(|&x| x == "pub") else { continue };
            if w[..k].iter().any(|x| !["instance", "pattern", "unfoldable", "abbrev", "axiom"].contains(x)) { continue }
            let name = match w.get(k + 1) { Some(&"from" | &"use" | &"mod") | None => continue, Some(&"data" | &"record" | &"ruleset") => w[k + 2], Some(x) => x };
            if base::open_module(&here) { m.insert(name.into(), here.clone()); }
        }
    }
}
/// The size of the item's value; 0 if it has none.
fn size(i: ItemId) -> usize { match decl(level::item_mask(i).0).kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => env().size(v), _ => 0 } }
/// f on each of todo, in chunks that don't depend on the number of threads.
fn each(threads: usize, todo: &[ItemId], deep: bool, open: Option<&'static Set<ItemId>>, f: impl Fn(&mut Tr, usize) + Sync) {
    chunked(threads, todo.len(), |k| 500 + if deep { size(todo[k]) } else { 0 }, 400_000, || { let mut t = Tr::new(); t.open = open; t }, f)
}
/// The largest first, so that none is left for the end; the rest in order, for the caches.
fn by_size(todo: &mut Vec<ItemId>) {
    todo.sort_by_cached_key(|&i| std::cmp::Reverse(Some(size(i)).filter(|&s| s > 20_000)));
}
fn module_of(i: ItemId) -> u32 { decl(level::item_mask(i).0).module }

/// A proof takes long if it has more than LARGE nodes, or if its item took more than DEAR steps to translate.
const LARGE: usize = 3000;
const DEAR: u64 = 300_000;

pub fn main(args: &[String]) {
    let t0 = std::time::Instant::now();
    let (out, base_dir) = (&args[0], &args[1]);
    let asked = args[2..].iter().map(|s| find(s).unwrap_or_else(|| { eprintln!("{s} isn't in the dump"); std::process::exit(2) })).collect();
    let _ = crate::sig::ASKED.set(asked);
    base::load(&format!("{base_dir}/NAMES.tsv"));
    level::load_base(&format!("{base_dir}/NAMES.tsv"));
    crate::names::init(base_dir);
    let mut fixed: Map<String, String> = Map::default();
    scan_base(std::path::Path::new(&format!("{base_dir}/src")), "ml", &mut fixed);
    for n in ["Path", "Unit", "tt", "⊥", "∥◌∥₁", "∣◌∣₁"] { fixed.insert(n.into(), "Prim".into()); }
    fixed.insert("◌≡◌".into(), "std.Path".into());
    for n in ["◌↔◌", "◌∨₁◌"] { fixed.insert(n.into(), "std.Logic".into()); }
    for c in items::all_constants() { for r in base::all(c) { if r.part != "fields" { fixed.insert(r.antt.clone(), r.module.clone()); } } }
    let roots: Vec<ItemId> = if sigs::on() { sigs::roots() } else { items::all_constants().into_iter().filter(|c| !env().twinned.contains_key(c)).collect() };
    let threads = items::threads();
    let cl = items::closure_of(&roots, threads, &base::is_base);
    let mut order = cl.order;
    eprintln!("{} items to translate ({:.1} s)", order.len(), t0.elapsed().as_secs_f64());
    let renew = |t: &mut Tr| if t.cx.nodes.len() > 20_000_000 { let o = t.open; *t = Tr::new(); t.open = o };

    let running: &'static Mutex<Map<ItemId, (std::time::Instant, &str)>> = Box::leak(Default::default());
    std::thread::spawn(move || loop {
        std::thread::sleep(std::time::Duration::from_secs(20));
        for (&i, s) in running.lock().unwrap().iter() { if s.0.elapsed().as_secs() > 15 { eprintln!("  running {} s: {} ({})", s.0.elapsed().as_secs(), level::show_item(i), s.1) } }
    });
    // Pass 1: what signatures and bodies need. Items that the translation names beyond the closure join it.
    let mut needs: Map<ItemId, (Vec<ItemId>, Vec<ItemId>)> = Map::default();
    let mut known: Set<ItemId> = order.iter().copied().collect();
    let mut todo = order.clone();
    // the items that 'used' brings beyond those known
    let more = |used: Vec<ItemId>, known: &mut Set<ItemId>| -> Vec<ItemId> {
        let new: Vec<ItemId> = used.into_iter().filter(|i| !known.contains(i)).collect();
        if new.is_empty() { return new }
        items::closure_of(&new, threads, &base::is_base).order.into_iter().filter(|&i| known.insert(i)).collect()
    };
    let first_pass = |todo: &[ItemId], needs: &mut Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>| -> Vec<ItemId> {
        let res = Mutex::new((vec![], Set::default()));
        each(threads, todo, false, None, |t, k| {
            renew(t);
            running.lock().unwrap().insert(todo[k], (std::time::Instant::now(), "needs"));
            let d = t.translate(todo[k], false);
            running.lock().unwrap().remove(&todo[k]);
            let mut g = res.lock().unwrap();
            g.0.push((todo[k], (d.sig_needs, d.data_needs)));
            g.1.extend(t.l.used.iter().map(|u| u.0));
        });
        let (r, used) = res.into_inner().unwrap();
        needs.extend(r);
        used.into_iter().collect()
    };
    while !todo.is_empty() {
        let used = first_pass(&todo, &mut needs);
        todo = more(used, &mut known);
        order.extend(&todo);
    }
    // the least set with what Lean doesn't mark irreducible, what signatures need, and what the bodies of its members need
    let close = |needs: &Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>, order: &[ItemId]| {
        let mut open: Set<ItemId> = Set::default();
        let mut stack: Vec<ItemId> = order.iter().copied().filter(|&i| { let c = level::item_mask(i).0; open_by_mark(c) || matches!(decl(c).kind, Kind::Def(..)) && decl(c).red != Red::Irreducible }).collect();
        let marked = stack.len();
        stack.extend(needs.values().flat_map(|n| &n.0));
        while let Some(i) = stack.pop() { if open.insert(i) { if let Some(n) = needs.get(&i) { stack.extend(&n.1) } } }
        eprintln!("{} items, {} unfold everywhere ({marked} because Lean doesn't mark them irreducible) ({:.1} s)", order.len(), open.len(), t0.elapsed().as_secs_f64());
        &*Box::leak(Box::new(open))
    };
    let mut open: &'static Set<ItemId> = close(&needs, &order);
    crate::kernel::set_open(open.iter().map(|&i| level::item_mask(i).0));

    // Pass 2: the terms.
    struct Text { unit: Mutex<Option<(Unit, Vec<(ItemId, &'static str)>)>>, lines: Vec<String>, deps: Vec<ItemId>, extra: Vec<ItemId>, fail: Option<Fail>, micros: u64 }
    let mut texts: Map<ItemId, Text> = Map::default();
    let homes: OnceLock<Map<String, String>> = OnceLock::new();
    let emit = |i: ItemId, u: &mut Unit, used: &[(ItemId, &'static str)], fail: &mut Option<Fail>| -> Vec<String> {
        // A theorem that is shut is three items for antt's kernel, each with the statement; one that is open is one.
        // But what comes after an open theorem waits for its proof, so proofs that take long stay shut.
        if !crate::sig::shown(level::item_mask(i).0) {
            for s in &mut u.slots {
                let (true, Body::Term(b)) = (matches!(s.kind, "thm" | "aux" | "opaque") && s.unfolding.is_empty(), &s.body) else { continue };
                s.abbrev = u.o.steps <= DEAR && u.o.dag_size(&[*b]) <= LARGE;
            }
        }
        let mut here: Map<String, String> = Map::default();
        let own = crate::names::module_of(i);
        for &(u, part) in used { if base::row(u, part).is_some() { continue } here.insert(base::item_name(u, part), crate::names::module_of(u)); }
        let unfold_names = |k: u32| u.unfolds[k as usize].clone();
        let opts = print::Opts::new(&unfold_names);
        let module = |n: &str| here.get(n).or(fixed.get(n)).or(homes.get().and_then(|h| h.get(n))).cloned().or_else(|| crate::names::names().home(n)).unwrap_or(own.clone());
        let mut lines = vec![];
        let mut k = 0;
        while k < u.slots.len() {
            let g = u.slots[k].mutual;
            let n = if g == 0 { 1 } else { u.slots[k..].iter().take_while(|s| s.mutual == g).count() };
            let one = |ss: &[Slot]| attempt(|| if g == 0 { print::emit(&u.o, &ss[0], &opts) } else { print::emit_mutual(&u.o, &ss.iter().collect::<Vec<_>>(), &opts) });
            let e = one(&u.slots[k..k + n]).or_else(|f| { *fail = Some(f); u.slots[k].body = Body::Hole; u.slots[k].abbrev = false; one(&u.slots[k..k + n]) });
            if let Ok(e) = e { lines.push(print::json(&e, &module)) }
            k += n;
        }
        let bytes: usize = lines.iter().map(|l: &String| l.len()).sum();
        if bytes > 1_500_000 { eprintln!("  large: {} {bytes} bytes, {} Lean nodes, {} AnTT nodes, {} variables", level::show_item(i), size(i), u.o.nodes.len(), u.o.vars.len()) }
        lines
    };
    let one_item = |t: &mut Tr, i: ItemId| -> Text {
        renew(t);
        let start = std::time::Instant::now();
        running.lock().unwrap().insert(i, (start, "term"));
        clock(true);
        let mut d = crate::split::translate(t, i);
        if d.fail.is_none() && t.l.dear && matches!(decl(level::item_mask(i).0).kind, Kind::Thm(_)) && !env().twinned.contains_key(&level::item_mask(i).0) {
            let u = t.other.get_or_insert_with(|| Box::new(Tr::new()));
            renew(u);
            (u.open, u.cx.k.low) = (t.open, true);
            let e = crate::split::translate(u, i);
            if e.fail.is_none() && u.l.o.nodes.len() < t.l.o.nodes.len() * 2 + 2000 { d = e; std::mem::swap(&mut t.l, &mut u.l) }
        }
        clock(false);
        t.l.o.steps = t.cx.k.steps;
        let mut u = Unit { o: std::mem::take(&mut t.l.o), slots: std::mem::take(&mut d.slots), unfolds: t.l.split.unfolds.clone() };
        let used: Vec<_> = t.l.used.iter().copied().collect();
        u.rebuild(&Map::default());
        running.lock().unwrap().remove(&i);
        let mut deps: Vec<ItemId> = t.l.used.iter().map(|u| u.0).filter(|&u| u != i).collect();
        deps.sort(); deps.dedup();
        Text { unit: Mutex::new(Some((u, used))), lines: vec![], deps, extra: d.extra_needs, fail: d.fail, micros: start.elapsed().as_micros() as u64 }
    };
    todo = order.clone();
    while !todo.is_empty() {
        by_size(&mut todo);
        let res: Vec<OnceLock<Text>> = todo.iter().map(|_| OnceLock::new()).collect();
        each(threads, &todo, true, Some(open), |t, k| { let _ = res[k].set(one_item(t, todo[k])); });
        let mut used: Set<ItemId> = Set::default();
        for (k, r) in res.into_iter().enumerate() { let r = r.into_inner().unwrap(); used.extend(&r.deps); needs.entry(todo[k]).or_default().0.extend(&r.extra); texts.insert(todo[k], r); }
        todo = more(used.into_iter().collect(), &mut known);
        let mut fresh = todo.clone();
        while !fresh.is_empty() { let used = first_pass(&fresh, &mut needs); fresh = more(used, &mut known); todo.extend(&fresh) }
        order.extend(&todo);
        // A name that has become open does no harm on an unfolding line, so only its own text is made again.
        let again = close(&needs, &order);
        todo.extend(order.iter().filter(|i| texts.contains_key(i) && again.contains(i) && !open.contains(i)));
        open = again;
    }
    // The files: in each module every item after what it names.
    let mut by_module: Map<u32, Vec<ItemId>> = Map::default();
    let mut seen: Set<ItemId> = Set::default();
    for &r in &order {
        if !seen.insert(r) { continue }
        let mut stack = vec![(r, 0)];
        while let Some((i, k)) = stack.pop() {
            match texts[&i].deps.get(k) {
                Some(&d) => { stack.push((i, k + 1)); if module_of(d) == module_of(i) && seen.insert(d) { stack.push((d, 0)) } }
                None => by_module.entry(module_of(i)).or_default().push(i),
