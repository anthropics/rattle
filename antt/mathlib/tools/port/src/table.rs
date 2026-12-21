


            [] => {}
            [arity, code, w] => { p.kind = PK::Type { arity: arity.parse().unwrap(), el: p.plain }; (p.code_mode, p.code) = unbracket(code); who = w }
            [h] => p.kind = PK::Proof(shape(t, &mut h.chars())),
            _ => panic!("interface.tsv: can't read the binder {b}"),
            PK::Data => {}
            PK::Proof(h) => { o.push(','); shape_text(t, h, &mut o) }
            PK::Type { arity, .. } => o.push_str(&format!(",{arity},{},{}{}", bracket(p.code_mode, &p.code), if s.takes[i] { "m" } else { "" }, if s.coded_takes[i] { "c" } else { "" })),
        'E' => Shape::El, 'R' => Shape::Rec, '≡' => Shape::Path, '⊤' => Shape::True, '⊥' => Shape::False,
        'Π' => Shape::Pi(None, next(t)), '¬' => Shape::Not(next(t)), '∃' => Shape::Ex(next(t)),
        _ => { let (a, b) = (next(t), next(t)); match c { '→' => Shape::Pi(Some(a), b), '×' => Shape::And(a, b), '↔' => Shape::Iff(a, b), _ => Shape::Or(a, b) } }
        format!("{}\t{}\t{}\t{s}\t{}\n", show(c), crate::base::pattern_text(&p), format!("{}{}", if *open { "open" } else { "shut" }, if crate::clauses::done(*i) { ",clauses" } else { "" }), names.join(" "))
        if anon { x.remove(0); }
        if p.anon { o.push_str(",-") }
        if w[2].ends_with("clauses") { crate::clauses::mark(i) }
        let (c, p) = level::item_const(*i);
        let (mode, name) = unbracket(x.remove(0));
        let anon = x.first() == Some(&"-");
        let i = level::item(find(w[0])?, zeros);
        let mut p = Param { anon, name, mode, kind: PK::Data, code: String::new(), code_mode: Mode::Inst, coded: None, plain: crate::level::plain(crate::level::item_mask(i).0).iter().any(|p| p.0 == s.params.len()) };
        let mut who = "";
        let mut x: Vec<&str> = b.split(',').collect();
        let s = attempt(|| { let s = t.sig(*i); text(&mut t, &s) }).unwrap_or_default();
        let zeros = w[1].chars().enumerate().fold(0, |z, (k, x)| z | ((x == '0') as level::Mask) << k);
        match p.kind {
        match x[..] {
        o.push(' ');
        o.push_str(&bracket(p.mode, &p.name));
        s.coded_takes.push(who.contains('c'));
        s.params.push(p);
        s.takes.push(who.contains('m'));
        Shape::And(a, b) => ('×', vec![a, b]), Shape::Iff(a, b) => ('↔', vec![a, b]), Shape::Or(a, b) => ('∨', vec![a, b]),
        Shape::El | Shape::Var => ('E', vec![]), Shape::Rec => ('R', vec![]), Shape::Path => ('≡', vec![]), Shape::True => ('⊤', vec![]), Shape::False => ('⊥', vec![]),
        Shape::Not(a) => ('¬', vec![a]), Shape::Ex(a) => ('∃', vec![a]),
        Shape::Pi(None, b) => ('Π', vec![b]), Shape::Pi(Some(a), b) => ('→', vec![a, b]),
        Some((i, Row { open: w[2].starts_with("open"), sig: w[3], present: w[4].split(' ').any(present) }))
        }
        }
    (m, c.as_str().into())
    ["main", "form"].iter().any(|p| present(&crate::base::item_name(ind, p)))
    all.filter(|n| kept.contains(n)).collect()
    c.next_back();
    for (i, p) in s.params.iter().enumerate() {
    for b in w {
    for p in parts { shape_text(t, p, o) }
    if !on() { return None }
    if level::is_copy(i) { return false }
    if s.form { o.push_str(",form") }
    if s.rigid { o.push_str(",rigid") }
    let (c, parts) = match t.shape(s) {
    let all = lines().flat_map(|w| w[4].split(' ')).filter(|n| !n.is_empty());
    let c = s.next().unwrap();
    let head: Vec<&str> = w.next().unwrap().split(',').collect();
    let ind = match (&decl(decl(i).proj.map_or(i, |p| p.ctor)).kind, has(i)) { (Kind::Ctor { ind, .. }, true) => *ind, (Kind::Rec(r), true) => r.ind, _ => return false };
    let kept: Set<&str> = std::fs::read_to_string(f).unwrap().leak().lines().map(|l| l.split('\t').next().unwrap()).collect();
    let m = match c.next() { Some('{') => Mode::Implicit, Some('⦃') => Mode::Inst, _ => Mode::Explicit };
    let mut c = s.chars();
    let mut next = |t: &mut Tr| shape(t, s);
    let mut o = match s.res { Res::Data => "data".into(), Res::Former => "type".into(), Res::Pred => "prop".into(), Res::Proof(h) => { let mut o = String::new(); shape_text(t, h, &mut o); o } };
    let mut rows: Vec<String> = items.iter().map(|(i, open, names)| {
    let mut s = Sig { params: vec![], res, takes: vec![], coded_takes: vec![], forms: vec![], rigid: head.contains(&"rigid"), form: head.contains(&"form"), broken: false };
    let mut t = Tr::new();
    let mut w = rows().get(&i).map(|r| r.sig).filter(|s| !s.is_empty())?.split(' ');
    let Ok(f) = std::env::var("TR_LIB_NAMES") else { return all.collect() };
    let r = match c {
    let res = match head[0] { "data" => Res::Data, "type" => Res::Former, "prop" => Res::Pred, h => Res::Proof(shape(t, &mut h.chars())) };
    let top = env().modules[m as usize].name.split('.').next().unwrap();
    o
    o.push(c);
    ROWS.get_or_init(|| lines().filter_map(|w| {
    rows.sort();
    Some(s)
    std::fs::write(path, format!("lean\tpattern\tunfolds\tsignature\tnames\n{}", rows.concat())).unwrap()
    t.sh(r)
    top.starts_with("Tr") || top.starts_with("Link") || "Mathlib Init Std Lean Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient".split(' ').any(|p| p == top)
    }
    }
    }).collect())
    }).collect();
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! interface.tsv: what a library that was translated before offers to its clients. A row has the Lean name, the pattern, whether
//! only what the library lacks. TR_LIB_NAMES lists the names that the library still has, if it has dropped some.
//! the item unfolds everywhere (and whether its body is clauses), its signature and the names that it declares. With TR_LIB, a run takes these from the table and writes
/// - for an arrow; a shape; or the arity of a family, its code, and who takes that (m: the item, c: its code).
/// A constructor, recursor or projection of a type that the library has.
/// A module of Lean's core, of Mathlib or of what they stand on.
/// items: each with whether it is open and the names that it declares.
/// The client's module for what it writes of a Lean module.
/// The items of which the library still has a name.
/// The library's constants by their Lean names, each with whether it unfolds everywhere.
/// The result (data, type, prop or a shape, with the marks form and rigid), then for each binder its name in brackets and, after commas:
/// TR_HELD: the run writes, for each item of the table that the roots' statements reach (all, without roots), what holds the library to Lean's type and body.
fn bracket(m: Mode, x: &str) -> String { match m { Mode::Explicit => format!("({x})"), Mode::Implicit => format!("{{{x}}}"), Mode::Inst => format!("⦃{x}⦄") } }
fn lines() -> impl Iterator<Item = Vec<&'static str>> { TEXT.unwrap_or("").lines().skip(1).map(|l| l.split('\t').collect()) }
fn part(i: ItemId) -> bool {
fn rows() -> &'static Map<ItemId, Row> {
fn shape(t: &mut Tr, s: &mut std::str::Chars) -> Sh {
fn shape_text(t: &mut Tr, s: Sh, o: &mut String) {
fn unbracket(s: &str) -> (Mode, String) {
pub fn client_module(m: u32, name: &str) -> String { if on() && library_module(m) { format!("Support.{name}") } else { name.into() } }
pub fn constants() -> Map<&'static str, bool> { lines().filter(|w| w[1].is_empty()).map(|w| (w[0], w[2].starts_with("open"))).collect() }
pub fn has(i: ItemId) -> bool { on() && rows().contains_key(&i) }
pub fn held() -> bool { static ON: LazyLock<bool> = LazyLock::new(|| std::env::var_os("TR_HELD").is_some()); *ON && on() }
pub fn items() -> Vec<ItemId> { let mut v: Vec<ItemId> = rows().keys().copied().collect(); v.sort(); v }
pub fn keeps(i: ItemId) -> bool { rows().get(&i).is_some_and(|r| r.present) || present(&crate::base::item_name(i, "main")) || part(i) }
pub fn kept() -> impl Iterator<Item = ItemId> { rows().keys().copied().filter(|&i| keeps(i)) }
pub fn library_module(m: u32) -> bool {
pub fn on() -> bool { TEXT.is_some() }
pub fn open(i: ItemId) -> Option<bool> { if on() { rows().get(&i).map(|r| r.open) } else { None } }
pub fn present(name: &str) -> bool { on() && PRESENT.contains(name) }
pub fn sig(t: &mut Tr, i: ItemId) -> Option<Sig> {
pub fn text(t: &mut Tr, s: &Sig) -> String {
pub fn write(path: &str, items: &[(ItemId, bool, Vec<String>)]) {
static PRESENT: LazyLock<Set<&'static str>> = LazyLock::new(|| {
static ROWS: OnceLock<Map<ItemId, Row>> = OnceLock::new();
static TEXT: LazyLock<Option<&'static str>> = LazyLock::new(|| std::env::var("TR_LIB").ok().map(|f| &*std::fs::read_to_string(&f).unwrap_or_else(|e| panic!("{f}: {e}")).leak()));
struct Row { open: bool, sig: &'static str, present: bool }
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::Mode;
use crate::sig::*;
use crate::tr::Tr;
use crate::util::*;
use std::sync::{LazyLock, OnceLock};
}
}
}
}
}
}
}
}
}
});
