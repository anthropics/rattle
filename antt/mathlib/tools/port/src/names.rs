// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AnTT names for Lean's constants, binders, fields and modules.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::term::*;
use crate::util::*;
use std::sync::{OnceLock, RwLock};

const KEYWORDS: &str = "data record deriving module where use mod pub package open as unfoldable abbrev axiom unfold unfolding ruleset mutual infix infixl infixr elim let in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com instance pattern syntax → × ↦ = | : [ ] ← ⊔ ∀ ∧ ∨ _";
const PRIM: &str = "rw rw⁻¹ simp search grw cc omega grind grind_qf hlevel assumption reify first_of cap V vin vproj in_s out_s Id refl J tr J' coerced Unit tt IsProp IsSet ⊥ absurd ¬◌ Dec yes no Discrete ∥◌∥₁ ∣◌∣₁ squash₁ ∥∥₁_rec Path";
const KEPT: &str = "atom atomₙ atomᵥ atomₚ ml std native Prim Lib some none inl inr true false zero suc nil cons lt eq gt sym ap subst U El Ω at only with out";

#[derive(Default)]
pub struct Names {
    /// By Lean's name; empty if it is no constant.
    own: Vec<String>,
    taken: Set<String>,
    keywords: Set<&'static str>,
    /// The whole module of a name that is written by hand.
    homes: Map<String, String>,
    ctors: Set<String>,
    by_name: Map<String, Name>,
    parts: RwLock<Map<String, Name>>,
    /// The names of the lemmas for proofs of classes, by their keys; and all of them.
    found: RwLock<(Map<String, String>, Set<String>)>,
    modules: Vec<String>,
    module_ids: Map<String, u32>,
    /// What no readable binder is called.
    reserved: Set<String>,
    /// Names that the base only uses: the table may have them.
    brought: Set<String>,
    labels: Map<Name, Vec<String>>,
    made: RwLock<Map<Name, Vec<String>>>,
}
/// No further lemma gets a name, as no draft would declare it.
pub static CLOSED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
const RESERVED: &str = "atom atomₙ atomᵥ atomₚ ml std native Prim Lib yes no refl tt zero suc true false some none inl inr rw simp omega grind hlevel assumption reify split at only with if then else out Id El Coded";
/// The constructors that calls of reify name.
const ATOMS: [(&str, &str); 4] = [("Solver.Expr.var", "atom"), ("Solver.Exp.nvar", "atomₙ"), ("Solver.Vec.vec", "atomᵥ"), ("Solver.Fm.atom", "atomₚ")];
static NAMES: OnceLock<Names> = OnceLock::new();
/// base: the folder base, with the library's Base, SolverAdapter and Link in src (tables.sh). The names in TR_NAMES were given before, and stay.
pub fn init(base: &str) { let _ = NAMES.set(Names::build(base)); }
pub fn names() -> &'static Names { NAMES.get().unwrap() }

fn components(s: &str) -> Vec<&str> {
    let (mut r, mut from, mut deep) = (vec![], 0, false);
    for (i, c) in s.char_indices() {
        match c { '«' => deep = true, '»' => deep = false, '.' if !deep => { r.push(&s[from..i]); from = i + 1 } _ => {} }
    }
    r.push(&s[from..]);
    r
}
/// Without the private prefix and the macro scopes.
fn user(s: &str) -> Vec<&str> {
    let mut c = components(s);
    if c[0] == "_private" { if let Some(i) = c.iter().position(|&x| x == "«0»" || x == "0") { c.drain(..=i); } }
    if let Some(i) = c.iter().position(|&x| x == "_@") { c.truncate(i.max(1)) }
    c
}
fn clean(s: &str) -> String {
    let s: String = s.chars().filter(|c| !"«»✝".contains(*c)).map(|c| {
        let odd = "(){}⦃⦄.;,@\"◌-".contains(c) || c.is_whitespace() || c.is_control()
            || matches!(c as u32, 0x590..=0x8ff | 0x200b..=0x200f | 0x2028..=0x202e | 0x2060..=0x206f | 0xfb1d..=0xfdff | 0xfe00..=0xfe0f | 0xfe70..=0xfeff | 0xad);
        if odd { '_' } else if c == '′' { '\'' } else { c }
    }).collect();
    if s.starts_with(|c: char| c.is_ascii_digit() || c == '?' || c == '\'' || c == '!') || s.starts_with("b'") && s.len() > 2 { format!("x{s}") } else { s }
}
pub fn snake(s: &str) -> String {
    let cs: Vec<char> = s.chars().collect();
    let mut o = String::new();
    for (i, &c) in cs.iter().enumerate() {
        if c.is_ascii_uppercase() {
            let low = i > 0 && (cs[i - 1].is_ascii_lowercase() || cs[i - 1].is_ascii_digit());
            let next = i > 0 && i + 1 < cs.len() && cs[i - 1].is_ascii_uppercase() && cs[i + 1].is_ascii_lowercase();
            if low || next { o.push('_') }
            o.push(c.to_ascii_lowercase())
        } else { o.push(c) }
    }
    o
}
fn capital(s: &str) -> String { let mut c = s.chars(); match c.next() { Some(x) => format!("{}{}", x.to_ascii_uppercase(), c.as_str()), None => String::new() } }
/// s with so many digits of a hash of c's whole name.
fn marked(c: Name, s: &str, digits: usize) -> String {
    let h = show(c).bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    format!("{s}-{}", &format!("{:016x}", h.rotate_left(29))[..digits])
}
/// X.cast_HASH or X.via_HASH, as seal.rs declares them
fn cast_kind(c: Name) -> Option<&'static str> {
    let (k, h) = show(c).rsplit('.').next()?.split_once('_')?;
    if h.len() != 6 || !h.bytes().all(|b| b.is_ascii_hexdigit()) || decl(c).range.is_some() { return None }
    ["cast", "via"].into_iter().find(|&x| x == k)
}
/// What one side of a cast names and the other does not: a sealed definition, else another written one.
fn cause(c: Name) -> String {
    let mut cx = Cx::default();
    let t = cx.import(decl(c).ty, &[], &[]);
    let (xs, to) = cx.open_pis(t, 1, env().binders(decl(c).ty).len());
    let Some(&x) = xs.last() else { return String::new() };
    let named = |e: E| { let (mut r, mut todo, mut seen) = (vec![], vec![e], Set::default()); while let Some(e) = todo.pop() { if !seen.insert(e) { continue } match cx.n(e) { N::Const(k, _) => if !r.contains(&k) { r.push(k) }, N::Local(..) => {} m => { let mut v = vec![]; m.map(|y, _| { v.push(y); y }); todo.extend(v.iter().rev()) } } } r };
    let (a, b) = (named(to), named(cx.local_type(x)));
    let apart: Vec<Name> = a.iter().filter(|k| !b.contains(k)).chain(b.iter().filter(|k| !a.contains(k))).copied().filter(|&k| decl(k).range.is_some() && !env().casts.contains(&k)).collect();
    let plain = |k: &&Name| !decl(**k).instance && decl(**k).proj.is_none() && !env().heads.contains(k) && !env().bundled.contains(k);
    let k = apart.iter().filter(plain).find(|&&k| sealed(k)).or(apart.iter().find(plain)).or(apart.first());
    k.map_or(String::new(), |&k| snake(&clean(user(show(k)).last().unwrap())).trim_end_matches('\'').into())
}
fn walk(d: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(r) = std::fs::read_dir(d) else { return };
    let mut v: Vec<_> = r.flatten().map(|e| e.path()).collect();
    v.sort();
    for p in v { if p.is_dir() { walk(&p, out) } else if p.extension().is_some_and(|x| x == "antt") { out.push(p) } }
}

impl Names {
    /// The names that the base declares, then those that it imports from outside.
    fn scan(&mut self, base: &str) {
        let src = std::path::Path::new(base).join("src");
        let (mut files, mut brought) = (vec![], vec![]);
        walk(&src.join("Base"), &mut files);
        for f in files {
            let m = format!("ml.{}", f.strip_prefix(&src).unwrap().with_extension("").to_str().unwrap().replace('/', "."));
            if !crate::base::open_module(&m) { continue }
            let text = std::fs::read_to_string(&f).unwrap();
            let (mut data, mut lines) = (false, text.lines().peekable());
            while let Some(l) = lines.next() {
                let w: Vec<&str> = l.split_whitespace().collect();
                if w.is_empty() || w[0].starts_with("--") { continue }
                let k = w.iter().take_while(|x| matches!(**x, "instance" | "pattern" | "unfoldable" | "abbrev" | "axiom" | "pub")).count();
                if w.get(k) == Some(&"from") && w.get(k + 2) == Some(&"use") {
                    let mut list = w[k + 3..].join(" ");
                    while let Some(more) = lines.next_if(|x| x.starts_with(' ')) { list.push_str(more) }
                    for x in list.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                        if let Some((_, y)) = x.split_once(" as ") { self.homes.entry(y.trim().into()).or_insert(m.clone()); }
                        else if !crate::base::open_module(w[k + 1]) { brought.push((x.to_string(), w[k + 1].to_string())) }
                    }
                    continue;
                }
                if !l.starts_with(' ') { data = false }
                if k > 0 && w[k - 1] == "pub" && w.len() > k + 1 && (!l.starts_with(' ') || !data) {
                    match w[k] {
                        "data" => { data = true; self.homes.entry(w[k + 1].into()).or_insert(m.clone()); }
                        "record" => { self.homes.entry(w[k + 1].into()).or_insert(m.clone()); }
                        "use" | "mod" | "open" | "ruleset" => {}
                        x => if !l.starts_with(' ') { self.homes.entry(x.into()).or_insert(m.clone()); },
                    }
                } else if data && l.starts_with("  ") && !l.starts_with("   ") {
                    if let Some(i) = w.iter().position(|&x| x == ":") { for x in &w[..i] { self.homes.entry(x.to_string()).or_insert(m.clone()); self.ctors.insert(x.to_string()); } }
                }
            }
        }
        for (x, m) in brought { if !self.homes.contains_key(&x) { self.brought.insert(x.clone()); self.homes.insert(x, m); } }
    }
    /// The names that the base has, and the constants that it has by hand.
    fn start(base: &str) -> (Names, Set<String>) {
        let mut n = Names { keywords: KEYWORDS.split(' ').collect(), ..Default::default() };
        // A constant of the base keeps its generated name only as a stem.
        let (mut based, mut twins): (Set<String>, Vec<String>) = Default::default();
        n.ctors.extend("yes no refl ∣◌∣₁ squash₁ some none inl inr true false nil cons [] ◌∷◌".split(' ').map(String::from));
        for l in std::fs::read_to_string(format!("{base}/NAMES.tsv")).unwrap_or_default().lines().skip(1) {
            let w: Vec<&str> = l.split('\t').collect();
            if w.len() > 4 && w[1] == "generic" && w[2] == "main" { based.insert(w[0].into()); }
            if w.len() > 4 && w[2] == "twin" && w[4] != "-" { twins.push(w[0].to_string()) }
            if w.get(7) == Some(&"con") && w[2] != "fields" { n.ctors.insert(w[3].into()); }
            if w.len() > 4 && w[2] != "fields" && !w[3].starts_with('.') { n.homes.entry(w[3].into()).or_insert(w[4].into()); }
        }
        n.scan(base);
        for x in twins { if n.brought.remove(&x) { n.homes.remove(&x); } }
        for x in crate::note::names() { if !x.3.is_empty() { n.homes.insert(x.0.into(), x.3.into()); } else if x.1.is_some() { n.homes.remove(x.0); } n.taken.insert(x.0.into()); for p in x.0.split('◌').filter(|p| !p.is_empty()) { n.taken.insert(p.into()); } }
        for x in PRIM.split(' ') { n.homes.entry(x.into()).or_insert("Prim".into()); }
        for x in ["Discrete", "Ordering", "dite", "ite"] { n.homes.remove(x); }
        n.reserved = KEYWORDS.split(' ').chain(RESERVED.split(' ')).map(String::from).collect();
        for x in crate::note::names() { if x.0.contains('◌') { n.reserved.extend(x.0.split('◌').map(String::from)) } }
        let mut files = vec![];
        walk(&std::path::Path::new(base).join("notation"), &mut files);
        walk(&std::path::Path::new(base).join("src"), &mut files);
        for f in files { for w in std::fs::read_to_string(f).unwrap_or_default().split(|c: char| c.is_whitespace() || "(){},.;".contains(c)) { if w.contains('◌') { n.reserved.extend(w.split('◌').map(String::from)) } } }
        for x in n.homes.keys() {
            n.taken.insert(x.clone());
            if x.contains('◌') { for p in x.split('◌').filter(|p| !p.is_empty()) { n.taken.insert(p.into()); } }
        }
        for x in KEYWORDS.split(' ').chain(KEPT.split(' ')) { n.taken.insert(x.into()); }
        (n, based)
    }
    fn build(base: &str) -> Names {
        let (mut n, based) = Names::start(base);
        let e = env();
        n.own = vec![String::new(); e.names.len()];
        for x in crate::note::names() { if let (Some(c), true) = (x.1, x.3.is_empty()) { n.by_name.insert(x.0.into(), c); if x.2 { n.own[c as usize] = x.0.into() } } }
        if let Ok(t) = std::env::var("TR_NAMES") {
            for l in std::fs::read_to_string(&t).unwrap_or_else(|e| panic!("{t}: {e}")).lines() {
                let w: Vec<&str> = l.split('\t').collect();
                match w[..] {
                    ["#labels", a, b] => if let Some(c) = find(a) { n.labels.insert(c, b.split(' ').filter(|x| !x.is_empty()).map(String::from).collect()); },
                    [a, b, ..] => if based.contains(a) || n.taken.insert(b.into()) || matches!(b, "some" | "none") || n.brought.remove(b) && n.homes.remove(b).is_some() { if let Some(c) = find(a) { n.own[c as usize] = b.into() } } else { eprintln!("names: the base has taken {b}, the name of {a}") },
                    _ => {}
                }
            }
        }
        // TR_CASTS: the names that casts were given before
        if let Ok(t) = std::env::var("TR_CASTS") {
            for l in std::fs::read_to_string(t).unwrap_or_default().lines() {
                let Some((a, b)) = l.split_once('\t') else { continue };
                if let Some(k) = a.strip_prefix("TrFound.") { let f = n.found.get_mut().unwrap(); f.0.insert(k.into(), b.into()); f.1.insert(b.into()); continue }
                match find(a) { Some(c) if !n.own[c as usize].is_empty() => {} c => if n.taken.insert(b.into()) { if let Some(c) = c { n.own[c as usize] = b.into() } } }
            }
        }
        // Constants that were written, and those that Lean made for them
        let every: Vec<Name> = e.modules.iter().flat_map(|m| m.decls.iter().copied()).collect();
        let mut all: Vec<Name> = every.iter().copied().filter(|&c| n.own[c as usize].is_empty()).collect();
        all.sort_by(|&a, &b| (show(a).starts_with("_private"), show(a).len(), show(a)).cmp(&(show(b).starts_with("_private"), show(b).len(), show(b))));
        let mut sort = vec![false; e.names.len()];
        let mut cx = Cx::default();
        let mut ask = all.clone();
        if all.len() < every.len() { for &c in &all { let cs = user(show(c)); ask.extend((1..cs.len()).filter_map(|i| find(&cs[..i].join(".")))) } ask.sort(); ask.dedup(); }
        for &c in &ask {
            let d = decl(c);
            if matches!(d.kind, Kind::Thm(_)) { continue }
            if cx.nodes.len() > 2_000_000 { cx = Cx::default() }
            let mut t = cx.import(d.ty, &[], &[]);
            while let N::Pi(_, b) = cx.n(t) { t = b }
            sort[c as usize] = matches!(cx.n(t), N::Sort(_));
        }
        // A cast that one declaration names is called after it.
        let mut users: Map<Name, Option<Name>> = Map::default();
        let casts: Set<Name> = all.iter().copied().filter(|&c| show(c).contains(".cast_") && cast_kind(c).is_some()).collect();
        let owner = |mut c: Name| { while decl(c).range.is_none() || show(c).rsplit('.').next().unwrap().starts_with('_') { match show(c).rsplit_once('.').and_then(|p| find(p.0)) { Some(p) => c = p, None => break } } c };
        for &c in every.iter().filter(|c| !casts.is_empty() && !casts.contains(c)) {
            let d = decl(c);
            let mut us = e.constants(d.ty);
            if let Kind::Def(v, _) = d.kind { us.extend(e.constants(v)) }
            for u in us { if casts.contains(&u) { let o = owner(c); let x = users.entry(u).or_insert(Some(o)); if *x != Some(o) { *x = None } } }
        }
        for &c in &all {
            if !n.own[c as usize].is_empty() { continue }
            let whole = components(show(c));
            let cs = user(show(c));
            let private = whole.len() - cs.len() - whole.iter().position(|&x| x == "_@").map_or(0, |i| whole.len() - i);
            let parent = (1..cs.len()).rev().find_map(|i| {
                let p = find(&whole[..private + i].join(".")).or_else(|| find(&cs[..i].join(".")))?;
                if n.own[p as usize].is_empty() { None } else { Some((i, p)) }
            });
            if let (Some(kind), Some(&Some(u))) = (cast_kind(c), users.get(&c)) { if !n.own[u as usize].is_empty() {
                let s = format!("{}-{kind}", n.own[u as usize]);
                let s = (1..).map(|k| if k == 1 { s.clone() } else { format!("{s}_{k}") }).find(|x| !n.taken.contains(x)).unwrap();
                n.give(c, s);
                continue;
            } }
            if let Some(kind) = cast_kind(c) {
                let (h, w) = (parent.map_or(String::new(), |p| format!("{}-", n.own[p.1 as usize])), cause(c));
                let s = format!("{h}{kind}{}{w}", if w.is_empty() { "" } else { "_" });
                let s = (1..).map(|k| if k == 1 && !w.is_empty() { s.clone() } else { format!("{s}_{k}") }).find(|x| !n.taken.contains(x)).unwrap();
                n.give(c, s);
                continue;
            }
            let s = match parent {
                Some((i, p)) => format!("{}-{}", n.own[p as usize], cs[i..].iter().map(|x| { let x = clean(x.trim_start_matches('_')); if sort[c as usize] { capital(&x) } else { snake(&x) } }).collect::<Vec<_>>().join("-")),
                None => cs.iter().enumerate().map(|(i, x)| { let x = clean(x.trim_start_matches('_')); if i + 1 < cs.len() || x.starts_with(|c: char| c.is_ascii_uppercase()) { x } else if sort[c as usize] { capital(&x) } else { snake(&x) } }).collect::<Vec<_>>().join("-"),
            };
            if based.contains(show(c)) { n.own[c as usize] = s } else { n.give(c, s) }
        }
        for &c in &every {
            if based.contains(show(c)) { continue }
            if let Some(a) = ATOMS.iter().find(|a| a.0 == show(c)) { n.own[c as usize] = a.1.into() }
            if crate::dec_arith::ADAPTER.iter().any(|a| a.1.split(' ').any(|x| x == show(c))) && e.modules[decl(c).module as usize].name.starts_with("Tr") { n.own[c as usize].push('ʷ') }
            n.by_name.insert(n.own[c as usize].clone(), c);
            if matches!(decl(c).kind, Kind::Ctor { ind, .. } if matches!(&decl(ind).kind, Kind::Ind(i) if i.fields.is_none() && (i.params > 0 || !decl(ind).levels.is_empty()))) { n.ctors.insert(n.own[c as usize].clone()); }
        }
        let bare: Vec<String> = n.ctors.iter().filter(|x| !x.contains('-')).cloned().collect();
        n.reserved.extend(bare);
        if !all.is_empty() { eprintln!("names: {} constants aren't in the table, for example {}", all.len(), show(all[0])) }
        // A module with children keeps its own text in a child.
        let mut parents: Set<String> = Set::default();
        for m in e.modules.iter().map(|m| &m.name) { let c = components(m); for i in 1..c.len() { parents.insert(c[..i].join(".")); } }
        for m in &e.modules {
            n.module_ids.insert(m.name.clone(), n.modules.len() as u32);
            let own = match m.name.as_str() { "TrOmega" => "Solve.Omega", "TrRing" => "Solve.Ring", "TrLin" => "Solve.Linear", "TrField" => "Solve.Field", "TrLogic" => "Solve.Logic", "TrInt" => "Solve.Int", "TrAbel" => "Solve.Abel", "TrShut" => "Solve.Shut", "TrNeeds" => "Solve.Needs", "LinkReal" => "LinkLaws.Real", "LinkField" => "LinkLaws.Field", "TrComplex" => "Solve.Complex", "TrOv" => "Solve.Overrides", "TrNote" => "Solve.Notation", _ => "" };
            if !own.is_empty() { n.modules.push(own.into()); continue }
