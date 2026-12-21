





                        brought.extend(list.split(',').map(str::trim).filter(|x| !x.is_empty()).map(|x| (x.to_string(), w[k + 1].to_string())));
                    else if !first && (count[s.as_str()] > 1 || brief || n.taken.contains(s)) { compose(true, *c) }
                    else { s.clone() };
                    if !crate::base::open_module(w[k + 1]) {
                    let mut list = w[k + 3..].join(" ");
                    let name = if matches!(w[k], "data" | "record") { w[k + 1] } else { w[k] };
                    None => if full || types.contains(&s) { o.push(s) },
                    self.homes.entry(name.into()).or_insert(m.clone());
                    Some(p) => o.push(word(Some(p), &s)),
                    while let Some(more) = lines.next_if(|x| x.starts_with(' ')) { list.push_str(more) }
                    }
                else { (4..).map(|k| hashed(c, &s, k)).find(|x| !self.taken.contains(x)).unwrap() };
                if i + 1 == cs.len() { o.push(word(Some(c), &s)); break }
                if in_base.contains(show(*c)) { n.own[*c as usize] = compose(true, *c) } else { n.give(*c, s) }
                if n.own[p as usize].is_empty() { None } else { Some((i, p)) }
                if root(*c) != first || !n.own[*c as usize].is_empty() { continue }
                if w.get(k) == Some(&"from") && w.get(k + 2) == Some(&"use") {
                if w.is_empty() || w[0].starts_with("--") { continue }
                let brief = !s.contains(['-', '_']) && (s.chars().count() < 5 || common.contains(s.as_str()) || stop.contains(s.as_str()));
                let k = w.iter().take_while(|x| matches!(**x, "instance" | "pattern" | "unfoldable" | "abbrev" | "axiom" | "pub")).count();
                let p = find(&whole[..private + i].join(".")).or_else(|| find(&cs[..i].join(".")))?;
                let s = clean(cs[i]);
                let s = if first && brief && show(*c).starts_with("_private") || show(*c).contains("._@.") { hashed(*c, &compose(true, *c), 4) }
                let w: Vec<&str> = l.split_whitespace().collect();
                match find(&cs[..=i].join(".")) {
                None => compose(true, c).replace("-_", "-"),
                Some((i, p)) => format!("{}-{}", n.own[p as usize], cs[i..].iter().map(|x| { let x = clean(x.trim_start_matches('_')); if is_type[c as usize] { capital(&x) } else { snake(&x) } }).collect::<Vec<_>>().join("-")),
                }
                }
                } else if k > 0 && w[k - 1] == "pub" && w.len() > k + 1 && w[k] != "use" && !l.starts_with(' ') {
            for (c, s) in &short {
            for i in 0..cs.len() {
            if !crate::base::open_module(&m) { continue }
            if !n.own[c as usize].is_empty() { continue }
            if c[0] == "Base" { c[0].push('\'') }
            if cx.nodes.len() > 2_000_000 { cx = Cx::default() }
            if d.range.is_none() { continue }
            if in_base.contains(show(c)) { continue }
            if in_base.contains(show(c)) { n.own[c as usize] = s } else { n.give(c, s) }
            if is_type[c as usize] { types.insert(capital(&s)); } else if !d.instance { fns.insert(s); }
            if low || next { o.push('_') }
            if matches!(d.kind, Kind::Thm(_)) { continue }
            if matches!(decl(c).kind, Kind::Ctor { ind, .. } if matches!(&decl(ind).kind, Kind::Ind(i) if i.fields.is_none() && (i.params > 0 || !decl(ind).levels.is_empty()))) { n.ctors.insert(n.own[c as usize].clone()); }
            if parents.contains(&m.name) { c.push("Root".into()) }
            if w.get(7) == Some(&"con") { n.ctors.insert(w[3].into()); }
            if w.len() > 4 && w[1] == "generic" && w[2] == "main" { in_base.insert(w[0].into()); }
            if w.len() > 4 && w[2] != "fields" { n.homes.entry(w[3].into()).or_insert(w[4].into()); }
            if x.contains('◌') { for p in x.split('◌').filter(|p| !p.is_empty()) { n.taken.insert(p.into()); } }
            is_type[c as usize] = matches!(cx.n(t), N::Sort(_));
            let cs = user(show(c));
            let cs = user(show(c));
            let d = decl(c);
            let low = i > 0 && (cs[i - 1].is_ascii_lowercase() || cs[i - 1].is_ascii_digit());
            let m = format!("ml.{}", f.strip_prefix(&src).unwrap().with_extension("").to_str().unwrap().replace('/', "."));
            let mut c: Vec<String> = components(&m.name).iter().map(|x| { let x = clean(x); if matches!(x.as_str(), "Lib" | "Root" | "Prim" | "ml" | "std" | "native") || n.keywords.contains(x.as_str()) { x + "'" } else { x } }).collect();
            let mut lines = text.lines().peekable();
            let mut o: Vec<String> = vec![];
            let mut t = cx.import(d.ty, &[], &[]);
            let next = i > 0 && i + 1 < cs.len() && cs[i - 1].is_ascii_uppercase() && cs[i + 1].is_ascii_lowercase();
            let parent = (1..cs.len()).rev().find_map(|i| {
            let primed = format!("{s}'");
            let private = whole.len() - cs.len() - whole.iter().position(|&x| x == "_@").map_or(0, |i| whole.len() - i);
            let s = clean(user(show(c)).last().unwrap());
            let s = match parent {
            let text = std::fs::read_to_string(&f).unwrap();
            let w: Vec<&str> = l.split('\t').collect();
            let whole = components(show(c));
            n.by_name.insert(n.own[c as usize].clone(), c);
            n.modules.push(c.join("."));
            n.taken.insert(x.clone());
            o.join("-")
            o.push(c.to_ascii_lowercase())
            s = if decl(c).range.is_some() && !show(c).starts_with("_private") && !self.taken.contains(&primed) { primed }
            while let N::Pi(_, b) = cx.n(t) { t = b }
            while let Some(l) = lines.next() {
            || matches!(c as u32, 0x590..=0x8ff | 0x200b..=0x200f | 0x2028..=0x202e | 0x2060..=0x206f | 0xfb1d..=0xfdff | 0xfe00..=0xfe0f | 0xfe70..=0xfeff | 0xad);
            }
            }
            }
            });
            };
        (n, in_base)
        // A module with children keeps its own text in a child named Root.
        // For one that the base stands for, the name is only the stem of the names under it, so it isn't taken.
        // The constants in the source are named first, and of them those without a namespace.
        // The short name leaves out a namespace that is neither a constant nor a word for a type.
        // What Lean generated is named after the constant that it belongs to.
        all.sort_by(|&a, &b| (show(a).starts_with("_private"), show(a).len(), show(a)).cmp(&(show(b).starts_with("_private"), show(b).len(), show(b))));
        antt_files(&src.join("Base"), &mut files);
        for &c in &all {
        for &c in &all {
        for &c in &every {
        for (_, s) in &short { *count.entry(s).or_insert(0) += 1 }
        for (x, m) in brought { self.homes.entry(x).or_insert(m); }
        for f in files {
        for first in [true, false] {
        for l in std::fs::read_to_string(format!("{base}/NAMES.tsv")).unwrap_or_default().lines().skip(1) {
        for m in &e.modules {
        for m in &e.modules { let c = components(&m.name); for i in 1..c.len() { parents.insert(c[..i].join(".")); } }
        for x in KEYWORDS.split(' ').chain(KEPT.split(' ')) { n.taken.insert(x.into()); }
        for x in n.homes.keys() {
        for x in PRIM.split(' ') { n.homes.entry(x.into()).or_insert("Prim".into()); }
        if !pattern.is_empty() { s.push('-'); s.extend(pattern.chars().map(|x| if x == '0' { '⁰' } else { 'ˢ' })) }
        if !self.parts.read().unwrap().contains_key(&s) { self.parts.write().unwrap().insert(s.clone(), c); }
        if c.is_ascii_uppercase() {
        if i > 0 { o.push(if prev && name { '-' } else { '_' }) }
        if let Some(m) = self.homes.get(name) { return Some(m.clone()) }
        if odd { '_' } else if c == '′' { '\'' } else { c }
        if pattern.is_empty() && matches!(part, "main" | "form") { return s }
        if s.is_empty() || s == "_" { s = "x".into() }
        if s.is_empty() || s.chars().all(|c| c == '_') { s = "x".into() }
        if s.starts_with('ℓ') && s.chars().nth(1).is_some_and(|c| c != '\'') && !s.ends_with('\'') { s.push('\'') }
        if self.keywords.contains(s.as_str()) { s.push('\'') }
        if self.taken.contains(&s) {
        let (mut files, mut brought) = (vec![], vec![]);
        let (mut n, in_base) = Names::of_base(base);
        let (mut types, mut fns): (Set<String>, Set<String>) = (Set::default(), FNS.split(' ').map(String::from).collect());
        let c = self.by_name.get(name).copied().or_else(|| self.parts.read().unwrap().get(name).copied())?;
        let common: Set<&str> = COMMON.split(' ').collect();
        let compose = |full: bool, c: Name| -> String {
        let core = w.trim_end_matches('\'');
        let e = env();
        let every: Vec<Name> = e.modules.iter().flat_map(|m| m.decls.iter().copied()).collect();
        let mut all = every.clone();
        let mut count: Map<&str, u32> = Map::default();
        let mut cx = Cx::default();
        let mut in_base: Set<String> = Set::default();
        let mut is_type = vec![false; e.names.len()];
        let mut n = Names { keywords: KEYWORDS.split(' ').collect(), ..Default::default() };
        let mut parents: Set<String> = Set::default();
        let mut s = clean(&user(hint).join("_"));
        let mut s = self.own[c as usize].clone();
        let mut s = snake(&clean(user(field).last().unwrap()));
        let name = ty || fns.contains(core) && !stop.contains(core);
        let odd = "(){}⦃⦄.;,@\"◌-".contains(c) || c.is_whitespace() || c.is_control()
        let root = |c: Name| user(show(c)).len() == 1;
        let short: Vec<(Name, String)> = all.iter().filter(|&&c| written(c)).map(|&c| (c, compose(false, c))).collect();
        let src = std::path::Path::new(base).join("src");
        let stop: Set<&str> = STOP.split(' ').collect();
        let ty = core.chars().any(|c| c.is_ascii_uppercase()) && types.contains(&capital(core)) && !(fns.contains(core) && core.starts_with(|c: char| c.is_ascii_lowercase()));
        let word = |c: Option<Name>, s: &str| if c.is_some_and(|c| is_type[c as usize]) { capital(s) } else { restyle(&types, &fns, &stop, s) };
        let written = |c: Name| { let d = decl(c); d.range.is_some() && !user(show(c)).last().unwrap().starts_with('_') || matches!(d.kind, Kind::Ctor { .. } | Kind::Ind(_)) };
        match c { '«' => quoted = true, '»' => quoted = false, '.' if !quoted => { r.push(&s[from..i]); from = i + 1 } _ => {} }
        match part { "main" | "form" => {} "code" => s.push('ᵖ'), p => { s.push('-'); s.push_str(p) } }
        n
        n.ctors.insert("∣◌∣₁".into());
        n.own = vec![String::new(); e.names.len()];
        n.scan(base);
        o.push_str(&if ty { capital(w) } else { snake(w) });
        prev = name;
        s
        s
        s
        self.own[c as usize] = s;
        self.taken.insert(s.clone());
        Some(format!("ml.{}", self.module_at(decl(c).module)))
        while self.taken.contains(&s) { s.push('\'') }
        while self.taken.contains(&s) { s.push('\'') }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else { o.push(c) }
        };
    /// A legal name for a binder, which no global or keyword has. Level parameters begin with ℓ, so a binder that does gets a prime.
    /// By Lean's name, and empty if that is no constant.
    /// Names c by s, with a prime or a hash if s is taken.
    /// Notes the names that the base's open modules declare, and then those that they import from other modules.
    /// The AnTT path of a Lean module, without the ml. in front.
    /// The module of each name that is written by hand.
    /// The module that declares a global.
    /// The name of a part of an item. pattern is "" or has 0 or _ for each level. part is main, form, code, or a word to put behind a dash.
    /// The names that `item` has made, each with its constant.
    /// The names that are taken from the start, and the Lean names of the constants that the base stands for.
    by_name: Map<String, Name>,
    c
    ctors: Set<String>,
    fn build(base: &str) -> Names {
    fn give(&mut self, c: Name, mut s: String) {
    fn label(&self, field: &str) -> String {
    fn of_base(base: &str) -> (Names, Set<String>) {
    fn scan(&mut self, base: &str) {
    for (i, &c) in cs.iter().enumerate() {
    for (i, c) in s.char_indices() {
    for (i, w) in s.split('_').enumerate() {
    for (k, b) in params.iter().enumerate() { let x = names().param(show(b.0)); kept.extend([names().param(&code_of(&x)), names().param(&format!("i{}", k + 1)), x]) }
    for f in raw { let mut s = names().label(show(f)); while r.contains(&s) || kept.contains(&s) { s.push('\'') } r.push(s) }
    for p in v { if p.is_dir() { antt_files(&p, out) } else if p.extension().is_some_and(|x| x == "antt") { out.push(p) } }
    format!("{s}-{}", &format!("{:016x}", h.rotate_left(29))[..digits])
    homes: Map<String, String>,
    if c[0] == "_private" { if let Some(i) = c.iter().position(|&x| x == "«0»" || x == "0") { c.drain(..=i); } }
    if let Some(i) = c.iter().position(|&x| x == "_@") { c.truncate(i.max(1)) }
    if n.ctors.contains(s) { return !matches!(s, "zero" | "suc") }
    if params.iter().map(|b| show(b.0)).any(|s| s.starts_with('_') || s.starts_with("inst") || s.is_empty() || s.starts_with("a.")) { kept.extend(["a".into(), "h".into()]) }
    if s.starts_with(|c: char| c.is_ascii_digit() || c == '?' || c == '\'' || c == '!') || s.starts_with("b'") && s.len() > 2 { format!("x{s}") } else { s }
    if s.trim_end_matches('\'').ends_with("-con") { return true }
    keywords: Set<&'static str>,
    let (mut o, mut prev) = (String::new(), false);
    let (mut r, mut from, mut quoted) = (vec![], 0, false);
    let (params, mut kept) = (env().binders(decl(structure).ty), vec![]);
    let cs: Vec<char> = s.chars().collect();
    let h = show(c).bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    let Kind::Ind(i) = &decl(structure).kind else { crate::fail!("names", "{} isn't an inductive type", show(structure)) };
    let mut c = components(s);
    let mut o = String::new();
    let mut r: Vec<String> = vec![];
    let mut v: Vec<_> = r.flatten().map(|e| e.path()).collect();
    let n = names();
    let Ok(r) = std::fs::read_dir(d) else { return };
    let raw: Vec<Name> = match &i.fields { Some(f) => f.clone(), None => env().binders(decl(i.ctors[0]).ty)[i.params..].iter().map(|b| b.0).collect() };
    let s: String = s.chars().filter(|c| !"«»✝".contains(*c)).map(|c| {
    modules: Vec<String>,
    o
    o
    own: Vec<String>,
    parts: RwLock<Map<String, Name>>,
    pub fn home(&self, name: &str) -> Option<String> {
    pub fn item(&self, c: Name, pattern: &str, part: &str) -> String {
    pub fn module_at(&self, m: u32) -> &str { &self.modules[m as usize] }
    pub fn param(&self, hint: &str) -> String {
    r
    r
    r.push(&s[from..]);
    s.trim_end_matches('\'').ends_with(['⁰', 'ˢ']) && n.parts.read().unwrap().get(s).is_some_and(|&c| n.ctors.contains(&n.own[c as usize]))
    taken: Set<String>,
    v.sort();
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
    }).collect();
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! AnTT names for Lean's constants, binders, fields and modules. The constants are named once, before the translation starts.
//! The text mentions globals without their modules, so each constant gets a name of its own: List.cons_append is List-cons-append.
/// A word that names a type gets a capital, and the others get snake case. A dash joins two words that both name a type or a function.
/// antt's reserved words and signs.
/// base is the folder with NAMES.tsv and src.
/// Is this a global whose type antt may fail to infer? These are the names that end in -con (translated constructors),
/// No constant and no binder takes these names.
/// s with so many digits of a hash of c's whole name.
/// s without the characters that antt doesn't allow in a name, and with an x in front if it can't begin a name.
/// the base's constructors other than zero and suc, and the functions that stand for the constructors of Lean's types with parameters or levels.
/// The components that the author wrote, without the private prefix and the macro scopes.
/// The labels of a structure's fields. They differ from each other and from the names that sig.rs may give its parameters.
/// The name of the code of a type so named.
/// The names of antt's Prim, which every module sees.
/// Words that binders take, so no constant is shortened to them.
/// Words that do, beside the names of Lean's definitions.
/// Words that don't name a function inside a lemma's name.
const COMMON: &str = "motive minor major value state index start stop first second third other result input output bound limit carrier proof order scale shift count length degree weight domain source target center radius point basis field group space cover chain heq inst this";
const FNS: &str = "eq ne le lt ge gt mem subset dvd add mul one zero sub div neg inv pow smul sup inf top bot";
const KEPT: &str = "ml std native Prim Lib some none inl inr true false zero suc nil cons lt eq gt sym ap subst U El Ω at only with out dec enc eqv dite iff_of_true out_eq";
const KEYWORDS: &str = "data record deriving module where use mod pub package open as unfoldable abbrev axiom unfold unfolding ruleset mutual infix infixl infixr elim let in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com instance pattern syntax → × ↦ = | : [ ] ← ⊔ ∀ ∧ ∨ _";
const PRIM: &str = "rw rw⁻¹ simp search grw cc omega grind grind_qf hlevel assumption reify first_of cap V vin vproj in_s out_s Id refl J tr J' coerced Unit tt IsProp IsSet ⊥ absurd ¬◌ Dec yes no Discrete ∥◌∥₁ ∣◌∣₁ squash₁ ∥∥₁_rec Path";
const STOP: &str = "left right of iff self comm assoc cancel symm trans refl mono pos nonneg neg' apply def ext congr inj rec cases induction to from on at by with and or not if then else aux lemma prime' le' mk elim intro val prop cast' id' spec injective surjective bijective same ne' eq' nil' is has exists forall unique imp true false lt' strict anti total antisymm irrefl asymm rfl simp norm' top' bot' get set' fun apply' coe' ind rev mp mpr left' right' base step lift' trichotomy wf a b c d e f g h i j k l m n p q r s t u v w x y z";
fn antt_files(d: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
fn capital(s: &str) -> String { let mut c = s.chars(); match c.next() { Some(x) => format!("{}{}", x.to_ascii_uppercase(), c.as_str()), None => String::new() } }
fn clean(s: &str) -> String {
fn components(s: &str) -> Vec<&str> {
fn hashed(c: Name, s: &str, digits: usize) -> String {
fn restyle(types: &Set<String>, fns: &Set<String>, stop: &Set<&str>, s: &str) -> String {
fn snake(s: &str) -> String {
fn user(s: &str) -> Vec<&str> {
impl Names {
pub fn code_of(x: &str) -> String { format!("c{x}") }
pub fn field(structure: Name, i: usize) -> String { fields(structure).swap_remove(i) }
pub fn fields(structure: Name) -> Vec<String> {
pub fn init(base: &str) { let _ = NAMES.set(Names::build(base)); }
pub fn is_ctor(s: &str) -> bool {
pub fn is_global(s: &str) -> bool { names().taken.contains(s) }
pub fn module_of(i: ItemId) -> String { format!("ml.{}", names().module_at(decl(level::item_const(i).0).module)) }
pub fn names() -> &'static Names { NAMES.get().unwrap() }
pub struct Names {
static NAMES: OnceLock<Names> = OnceLock::new();
use crate::env::*;
use crate::level::{self, ItemId};
use crate::term::*;
use crate::util::*;
use std::sync::{OnceLock, RwLock};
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
