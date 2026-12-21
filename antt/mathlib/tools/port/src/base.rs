// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! base/NAMES.tsv: the constants that are written by hand; and the names of items.
//! Its column forms has N for native statements, and E for codes under El.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::Mode;
use crate::util::*;
use std::sync::OnceLock;

/// The modules of base whose names translated text may use.
pub fn open_module(m: &str) -> bool {
    m.strip_prefix("ml.Base.").is_some_and(|m| "Codes.Fields Codes.Inductive Data Encode Exact.Aliases Exact.Cases Exact.Explicit Exact.Paths Exact.Short Given Lemmas Mere Nat Nat.Laws Notation.Classes Plain Primitives Quot Rat Reads Real Solve Steps".split(' ').any(|x| x == m))
}
pub struct Row {
    pub pattern: Vec<bool>, pub part: String, pub antt: String, pub module: String,
    /// mode, name, and the name of its code if that follows
    pub binders: Vec<(Mode, String, Option<(Mode, String)>)>,
    pub native: bool, pub open: String,
}
static ROWS: OnceLock<Map<Name, Vec<Row>>> = OnceLock::new();
/// Rows of the part twin: a type that antt's libraries have. The row's module gives its name and its constructors' names, and the rest is generated over it.
/// For a definition the row names the library's function, which is its body, and what unfolds with it.
pub struct Twin { pub module: String, pub labels: Vec<String>, pub line: Vec<String> }
static TWINS: OnceLock<Map<Name, Twin>> = OnceLock::new();
pub fn twin(item: ItemId) -> Option<&'static Twin> { let (c, z) = level::item_mask(item); if z == 0 { TWINS.get()?.get(&c).filter(|_| !matches!(decl(c).kind, Kind::Thm(_)) || level::plain(c).is_empty()) } else { None } }
pub fn twins() -> bool { TWINS.get().is_some_and(|t| !t.is_empty()) }
/// A structure whose twin has no η: its module has mk, the fields by their labels, eta, iota and coded.
pub fn made(item: ItemId) -> Option<&'static Twin> { TWINS.get()?.get(&item).filter(|t| t.line.first().is_some_and(|w| w == "made")) }
/// A pair of a datum and a law that is stored in another form (Stored, store, law), with η. The rest of the line opens the law.
pub fn view(s: ItemId) -> bool { made(s).is_some_and(|t| t.line.get(1).is_some_and(|w| w == "view")) }
/// The labels of its datum and of what it stores, if it is a record.
pub fn view_labels(s: ItemId) -> Option<[&'static str; 2]> { made(s).filter(|t| view(s) && t.labels.len() > 2).map(|t| [&t.labels[0][..], &t.labels[2][..]]) }
pub fn made_name(s: Name, part: &str) -> String { if part.starts_with(char::is_uppercase) { format!("{}-{part}", show(s)) } else { format!("{}_{part}", show(s).to_lowercase()) } }
/// It needs no use line.
pub fn whole_path(name: &str) -> bool { name.starts_with("std.") || name.starts_with("native.") || name.starts_with("Prim.") || name.starts_with("ml.") }
const TYPES: &str = "ml.Base.Std.Types";
/// For each twin of a type: its module, and the names there of the type and its constructors with the names that the translation gives them.
fn aliases() -> Vec<(&'static str, Vec<(String, String)>)> {
    let mut r: Vec<_> = TWINS.get().into_iter().flatten().filter(|t| t.1.module != "-").map(|(&c, t)| {
        let Kind::Ind(i) = &decl(c).kind else { panic!("{} is no type", show(c)) };
        let own = if t.module.starts_with("ml.") { vec![show(c).to_string()] } else { t.line.clone() };
        (&t.module[..], own.into_iter().zip([item_name(c, "main")].into_iter().chain(i.ctors.iter().map(|&k| item_name(k, "con")))).collect())
    }).collect();
    r.sort();
    r
}
/// The module of a twin's name, of its constructor's, or of a part.
pub fn twin_home(name: &str) -> Option<&'static str> {
    static HOMES: OnceLock<Map<String, &'static str>> = OnceLock::new();
    if whole_path(name) { return Some("Prim") }
    HOMES.get_or_init(|| {
        let parts = TWINS.get().into_iter().flatten().filter(|t| made(*t.0).is_some()).flat_map(|(&c, t)| "mk eta iota coded rec beta store Stored".split(' ').chain(t.labels.iter().map(|l| &l[..])).map(move |p| (made_name(c, p), &t.module[..])));
