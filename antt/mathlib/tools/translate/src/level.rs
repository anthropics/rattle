// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels. Lean's Sort u may be Prop, and the translation must know whether it is. So what is translated is an item: a constant,
//! with each such parameter either zero or a successor. The generic item has no zeros, and an item with zeros is a copy.
//! This file picks the item for each use of a constant, and writes AnTT's levels as text. The later steps work on items.
use crate::env::*;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{LazyLock, OnceLock, RwLock};

/// A generic item has its constant's name as its number; copies are numbered above all names.
pub type ItemId = u32;
/// A set of level parameters of one constant, by position.
pub type Mask = u64;

/// How a constant at given levels is translated.
#[derive(Clone)]
pub struct Use {
    pub item: ItemId,
    /// The sort parameters that are zero at the use.
    zeros: Mask,
    /// The item has a successor where the use has a zero. There it is taken at AnTT's level 0, with El p for the type.
    pub uniform: bool,
    /// The item's level arguments in AnTT.
    pub alevels: String,
}

/// The items that the base has by hand, as the zeros of each.
static BASE: OnceLock<Map<Name, Vec<Mask>>> = OnceLock::new();
/// Reads base/NAMES.tsv. It must be called before any use is resolved.
pub fn load_base(path: &str) {
    let mut m: Map<Name, Vec<Mask>> = Map::default();
    for l in std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}")).lines().skip(1) {
        let w: Vec<&str> = l.split('\t').collect();
        if w.len() < 5 || w[2] != "main" { continue }
        let Some(c) = find(w[0]) else { continue };
        let z = if w[1] == "generic" { 0 } else { w[1].chars().enumerate().fold(0, |z, (k, x)| z | ((x == '0') as Mask) << k) };
        m.entry(c).or_default().push(z);
    }
    for v in m.values_mut() { v.sort_by_key(|z| (std::cmp::Reverse(z.count_ones()), *z)) }
    let _ = BASE.set(m);
}
/// Most zeros first.
fn base_rows(c: Name) -> &'static [Mask] { BASE.get().and_then(|m| m.get(&c)).map_or(&[], |v| &v[..]) }

// Sort parameters: the level parameters where the translation depends on whether they are zero, as in Sort u.

const KNOWN: u64 = 1 << 63;
static SORT_PARAMS: OnceLock<Vec<AtomicU64>> = OnceLock::new();

fn bit(ps: &[Name], u: Name) -> Mask { ps.iter().position(|&p| p == u).map_or(0, |i| 1 << i) }
/// The parameters that tell whether an imax in l is zero or a max.
fn deciding(cx: &Cx, ps: &[Name], l: L) -> Mask {
    match cx.ln(l) {
        LN::Zero | LN::Param(_) => 0,
        LN::Succ(a) => deciding(cx, ps, a),
        LN::Max(a, b) => deciding(cx, ps, a) | deciding(cx, ps, b),
        LN::IMax(a, b) => if cx.is_zero(b) { 0 } else { deciding(cx, ps, a) | if cx.never_zero(b) { deciding(cx, ps, b) } else { bare(cx, ps, b) } },
    }
}
/// The parameters that must be known as zero or not before l - 1 can be written.
fn bare(cx: &Cx, ps: &[Name], l: L) -> Mask {
    // The parameters under no successor, and those under one in a part of a max or imax that is never dropped.
    fn go(cx: &Cx, ps: &[Name], l: L, under: bool) -> (Mask, Mask) {
        match cx.ln(l) {
            LN::Zero => (0, 0),
            LN::Param(u) => if under { (0, bit(ps, u)) } else { (bit(ps, u), 0) },
            LN::Succ(a) => go(cx, ps, a, true),
            LN::IMax(_, b) if cx.is_zero(b) => (0, 0),
            LN::Max(a, b) | LN::IMax(a, b) => {
                let (x, y) = (go(cx, ps, a, under), go(cx, ps, b, under));
                let sure = matches!(cx.ln(l), LN::Max(..)) || cx.never_zero(b);
                (x.0 | y.0, y.1 | if sure { x.1 } else { 0 })
            }
        }
    }
    let (a, b) = go(cx, ps, l, false);
    a & !b | deciding(cx, ps, l)
}
/// The set have, with the sort parameters that e shows added. Uses of the constants in block are skipped.
fn scan(e: Raw, ps: &[Name], mut have: Mask, block: &[Name]) -> Mask {
    let all = (1 << ps.len()) - 1;
    if have == all { return have }
    let mut later = vec![];
    {
        let mut cx = Cx::default();
        let ls: Vec<L> = ps.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
        let (cs, ss) = cx.uses(e, ps, &ls);
        for l in ss { have |= bare(&cx, ps, l) }
        for (c, ls) in cs {
            if block.contains(&c) { continue }
            for (i, &l) in cx.lss[ls as usize].iter().enumerate() {
                have |= deciding(&cx, ps, l);
                let b = bare(&cx, ps, l);
                if b & !have != 0 { later.push((c, i, b)) }
            }
        }
    }
    for (c, i, b) in later { if b & !have != 0 && sort_params(c) >> i & 1 == 1 { have |= b } }
    have
}
/// The types that are declared together with the type c, and their constructors.
pub fn block(c: Name) -> Vec<Name> {
    let all = &ind(c).all;
    all.iter().copied().chain(all.iter().flat_map(|&t| ind(t).ctors.iter().copied())).collect()
}
fn sort_params(c: Name) -> Mask {
    let d = decl(c);
    if d.levels.is_empty() { return 0 }
    let cell = &SORT_PARAMS.get_or_init(|| env().names.iter().map(|_| Default::default()).collect())[c as usize];
    let k = cell.load(Relaxed);
    if k & KNOWN != 0 { return k & !KNOWN }
    if d.levels.len() > 62 { crate::fail!("level", "{} has more than 62 level parameters", show(c)) }
    let r = match &d.kind {
        Kind::Ind(i) if i.all[0] != c => sort_params(i.all[0]),
        Kind::Ind(_) => { let b = block(c); b.iter().fold(0, |h, &m| scan(decl(m).ty, &decl(m).levels, h, &b)) }
        Kind::Ctor { ind, .. } => sort_params(*ind),
        // A recursor into any Sort has one more parameter than its type, and that one comes first.
        Kind::Rec(r) => { let s = d.levels.len() - decl(r.all[0]).levels.len(); sort_params(r.all[0]) << s | s as Mask }
        Kind::Axiom | Kind::Quot => scan(d.ty, &d.levels, 0, &[]),
        Kind::Def(v, _) | Kind::Opaque(v) | Kind::Thm(v) => {
            let h = scan(d.ty, &d.levels, structure_of(c).map_or(0, sort_params), &[]);
            scan(*v, &d.levels, h, &[c])
        }
    };
    cell.store(r | KNOWN, Relaxed);
    r
}
/// The structure of a projection function, if the two have the same level parameters.
fn structure_of(c: Name) -> Option<Name> {
    let d = decl(c);
    let Kind::Ctor { ind, .. } = decl(d.proj?.ctor).kind else { return None };
    (decl(ind).levels == d.levels).then_some(ind)
}

// Levels as text

/// A level in normal form: the greatest of the number k and of each parameter plus its number.
#[derive(PartialEq, Default)]
struct Norm { k: u32, ps: Vec<(Name, u32)> }
fn norm(cx: &Cx, l: L) -> Norm {
    fn go(cx: &Cx, l: L, k: u32, r: &mut Norm) {
        match cx.ln(l) {
            LN::Zero => r.k = r.k.max(k),
            LN::Param(u) => match r.ps.iter_mut().find(|p| p.0 == u) { Some(p) => p.1 = p.1.max(k), None => r.ps.push((u, k)) },
            LN::Succ(a) => go(cx, a, k + 1, r),
            LN::IMax(_, b) if cx.is_zero(b) => r.k = r.k.max(k),
            LN::IMax(_, b) if !cx.never_zero(b) => crate::fail!("undecided", "can't tell whether the level {} is zero", cx.show_level(l)),
            LN::Max(a, b) | LN::IMax(a, b) => { go(cx, a, k, r); go(cx, b, k, r) }
        }
    }
    let mut r = Norm::default();
    go(cx, l, 0, &mut r);
    r.ps.sort_by_key(|p| show(p.0));
    if r.ps.iter().any(|p| p.1 >= r.k) { r.k = 0 }
    r
}
impl Norm {
    fn text(&self) -> String {
        let many = self.ps.len() > 1 || self.k > 0;
        let mut parts: Vec<String> = self.ps.iter().map(|&(u, k)| {
            let u = level_name(u);
            if k == 0 { u } else if many { format!("({u} + {k})") } else { format!("{u} + {k}") }
        }).collect();
        if self.k > 0 || parts.is_empty() { parts.push(self.k.to_string()) }
        parts.join(" ⊔ ")
    }
}
/// A level parameter's name in AnTT. It begins with ℓ, which keeps it apart from the names of variables (see Names::param).
fn level_name(u: Name) -> String {
    let s = show(u);
    let good = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || ('₀'..='₉').contains(&c);
    if s.chars().all(good) { return format!("ℓ{s}") }
    let h = s.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    let head: String = s.chars().take_while(|&c| good(c)).collect();
    format!("ℓ{head}_{:x}", h & 0xffffff)
}
/// The text of l.
pub fn value(cx: &Cx, l: L) -> String { norm(cx, l).text() }
/// AnTT's level for Sort l, as text: l - 1 if l is never zero, and 0 for Prop, since El p is in Type 0.
pub fn alevel(cx: &Cx, l: L) -> String {
    let mut n = norm(cx, l);
    if n.ps.iter().any(|p| p.1 == 0) { crate::fail!("undecided", "can't subtract 1 from the level {} because a parameter in it may be zero", cx.show_level(l)) }
    for p in &mut n.ps { p.1 -= 1 }
    n.k = n.k.saturating_sub(1);
    n.text()
}

/// AnTT's level for Sort a is at most that for Sort b. Neither is Prop.
pub fn fits(cx: &Cx, a: L, b: L) -> bool {
    let (a, b) = (norm(cx, a), norm(cx, b));
    a.ps.iter().all(|p| b.ps.iter().any(|q| q.0 == p.0 && q.1 >= p.1)) && a.k <= b.ps.iter().map(|q| q.1).fold(b.k.max(1), u32::max)
}

// Items

/// A copy's number is a hash of it, so it doesn't depend on which thread asks first, unless two hashes collide.
static COPIES: LazyLock<RwLock<(Map<ItemId, (Name, Mask)>, Map<(Name, Mask), ItemId>)>> = LazyLock::new(Default::default);
pub fn item(c: Name, zeros: Mask) -> ItemId {
    if zeros == 0 { return c }
    if let Some(&i) = COPIES.read().unwrap().1.get(&(c, zeros)) { return i }
    let mut g = COPIES.write().unwrap();
    let mut i = (((c as u64) << 32 ^ zeros).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 34) as ItemId | 1 << 30;
    while g.0.get(&i).is_some_and(|&x| x != (c, zeros)) { i += 1 }
    g.0.insert(i, (c, zeros));
    g.1.insert((c, zeros), i);
    i
}
/// The constant and its zeros.
pub fn item_mask(i: ItemId) -> (Name, Mask) { if i as usize >= env().names.len() { COPIES.read().unwrap().0[&i] } else { (i, 0) } }
/// The constant, and for each level parameter whether it is zero.
pub fn item_const(i: ItemId) -> (Name, Vec<bool>) {
    let (c, z) = item_mask(i);
    (c, (0..decl(c).levels.len()).map(|k| z >> k & 1 == 1).collect())
}
/// The constant's name; a copy adds the parameters that are zero, as in c@u,v.
pub fn show_item(i: ItemId) -> String {
    let (c, z) = item_mask(i);
    if z == 0 { return show(c).into() }
    let us: Vec<&str> = decl(c).levels.iter().enumerate().filter(|p| z >> p.0 & 1 == 1).map(|p| show(*p.1)).collect();
    format!("{}@{}", show(c), us.join(","))
}
/// Levels for c's parameters: 0 for those in zeros, 1 for those in ones, u + 1 for any other sort parameter u, and u for the rest.
fn levels_at(cx: &mut Cx, c: Name, zeros: Mask, ones: Mask) -> Vec<L> {
    let s = sort_params(c);
    decl(c).levels.iter().enumerate().map(|(k, &u)| {
        let l = if (zeros | ones) >> k & 1 == 1 { cx.lzero() } else { cx.lmk(LN::Param(u)) };
        if zeros >> k & 1 == 0 && s >> k & 1 == 1 { cx.lsucc(l) } else { l }
    }).collect()
}
