// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! interface.tsv: what a library that was translated before offers to its clients. A row has the Lean name, the pattern, whether
//! the item unfolds everywhere (and whether its body is clauses), its signature and the names that it declares. With TR_LIB, a run takes these from the table and writes
//! only what the library lacks. TR_LIB_NAMES lists the names that the library still has, if it has dropped some.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::Mode;
use crate::sig::*;
use crate::tr::Tr;
use crate::util::*;
use std::sync::{LazyLock, OnceLock};

struct Row { open: bool, sig: &'static str, present: bool }
static TEXT: LazyLock<Option<&'static str>> = LazyLock::new(|| std::env::var("TR_LIB").ok().map(|f| &*std::fs::read_to_string(&f).unwrap_or_else(|e| panic!("{f}: {e}")).leak()));
static PRESENT: LazyLock<Set<&'static str>> = LazyLock::new(|| {
    let all = lines().flat_map(|w| w[4].split(' ')).filter(|n| !n.is_empty());
    let Ok(f) = std::env::var("TR_LIB_NAMES") else { return all.collect() };
    let kept: Set<&str> = std::fs::read_to_string(f).unwrap().leak().lines().map(|l| l.split('\t').next().unwrap()).collect();
    all.filter(|n| kept.contains(n)).collect()
});
static ROWS: OnceLock<Map<ItemId, Row>> = OnceLock::new();
fn lines() -> impl Iterator<Item = Vec<&'static str>> { TEXT.unwrap_or("").lines().skip(1).map(|l| l.split('\t').collect()) }
pub fn on() -> bool { TEXT.is_some() }
/// The library's constants by their Lean names, each with whether it unfolds everywhere.
pub fn constants() -> Map<&'static str, bool> { lines().filter(|w| w[1].is_empty()).map(|w| (w[0], w[2].starts_with("open"))).collect() }
fn rows() -> &'static Map<ItemId, Row> {
    ROWS.get_or_init(|| lines().filter_map(|w| {
        let zeros = w[1].chars().enumerate().fold(0, |z, (k, x)| z | ((x == '0') as level::Mask) << k);
        let i = level::item(find(w[0])?, zeros);
        if w[2].ends_with("clauses") { crate::clauses::mark(i) }
        Some((i, Row { open: w[2].starts_with("open"), sig: w[3], present: w[4].split(' ').any(present) }))
    }).collect())
}
/// TR_HELD: the run writes, for each item of the table that the roots' statements reach (all, without roots), what holds the library to Lean's type and body.
pub fn held() -> bool { static ON: LazyLock<bool> = LazyLock::new(|| std::env::var_os("TR_HELD").is_some()); *ON && on() }
/// The items of which the library still has a name.
pub fn kept() -> impl Iterator<Item = ItemId> { rows().keys().copied().filter(|&i| keeps(i)) }
pub fn keeps(i: ItemId) -> bool { rows().get(&i).is_some_and(|r| r.present) || present(&crate::base::item_name(i, "main")) || part(i) }
/// A constructor, recursor or projection of a type that the library has.
fn part(i: ItemId) -> bool {
    if level::is_copy(i) { return false }
    let ind = match (&decl(decl(i).proj.map_or(i, |p| p.ctor)).kind, has(i)) { (Kind::Ctor { ind, .. }, true) => *ind, (Kind::Rec(r), true) => r.ind, _ => return false };
    ["main", "form"].iter().any(|p| present(&crate::base::item_name(ind, p)))
}
pub fn items() -> Vec<ItemId> { let mut v: Vec<ItemId> = rows().keys().copied().collect(); v.sort(); v }
pub fn has(i: ItemId) -> bool { on() && rows().contains_key(&i) }
pub fn open(i: ItemId) -> Option<bool> { if on() { rows().get(&i).map(|r| r.open) } else { None } }
pub fn present(name: &str) -> bool { on() && PRESENT.contains(name) }
/// A module of Lean's core, of Mathlib or of what they stand on.
pub fn library_module(m: u32) -> bool {
    let top = env().modules[m as usize].name.split('.').next().unwrap();
    top.starts_with("Tr") || top.starts_with("Link") || "Mathlib Init Std Lean Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient".split(' ').any(|p| p == top)
}
/// The client's module for what it writes of a Lean module.
pub fn client_module(m: u32, name: &str) -> String { if on() && library_module(m) { format!("Support.{name}") } else { name.into() } }

fn shape_text(t: &mut Tr, s: Sh, o: &mut String) {
    let (c, parts) = match t.shape(s) {
        Shape::El | Shape::Var => ('E', vec![]), Shape::Rec => ('R', vec![]), Shape::Path => ('≡', vec![]), Shape::True => ('⊤', vec![]), Shape::False => ('⊥', vec![]),
        Shape::Pi(None, b) => ('Π', vec![b]), Shape::Pi(Some(a), b) => ('→', vec![a, b]),
        Shape::And(a, b) => ('×', vec![a, b]), Shape::Iff(a, b) => ('↔', vec![a, b]), Shape::Or(a, b) => ('∨', vec![a, b]),
        Shape::Not(a) => ('¬', vec![a]), Shape::Ex(a) => ('∃', vec![a]),
    };
    o.push(c);
    for p in parts { shape_text(t, p, o) }
}
fn shape(t: &mut Tr, s: &mut std::str::Chars) -> Sh {
    let c = s.next().unwrap();
