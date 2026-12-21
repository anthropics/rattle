// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! tr marks DUMP: a row for each declaration that has a place in Lean's sources: name, module, kind, marks of its type, of its value, and of both without instances.
//! tr update DUMP MARKS: what differs from the version that MARKS describes. A row has a word, the name, the module, and the old name or module.
//! The words: new, gone, renamed, moved; restated (another type), redefined (another body), respelled (only by what was renamed),
//! repathed (only in instance arguments), under (unchanged, but it names a restated or redefined definition, which ends the row).
use crate::env::*;
use crate::util::*;
use std::hash::Hasher;

fn text(s: &str) -> u64 { let mut h = std::collections::hash_map::DefaultHasher::new(); h.write(s.as_bytes()); h.finish() }
/// Without the module of a private name and the scopes of a hygienic one.
fn plain(c: Name) -> String {
    let s = show(c).split("._@.").next().unwrap();
    match s.strip_prefix("_private.").and_then(|r| r.split_once(".0.")) { Some((_, n)) => format!("_private.{n}"), None => s.into() }
}
fn written(c: Name) -> bool { decl(c).range.is_some() && !incidental(c) && !matches!(decl(c).kind, Kind::Ctor { .. } | Kind::Rec(_)) }
/// A generated definition counts by what it is, since its number moves.
fn stands(c: Name, seen: &mut Map<Name, Option<u64>>) -> Option<u64> {
    if let Some(&r) = seen.get(&c) { return r }
    seen.insert(c, Some(0));
    let d = decl(c);
    let r = match d.kind {
        Kind::Thm(_) => None,
        Kind::Def(v, _) | Kind::Opaque(v) if !written(c) && d.proj.is_none() && !d.aux_rec && !d.no_confusion => Some(env().mark(v, &d.levels, &[], &mut |k| stands(k, seen))),
        _ => Some(text(&plain(c))),
    };
    seen.insert(c, r);
    r
}
struct Row { module: String, kind: String, ty: u64, value: u64, bare: u64 }
fn rows() -> Vec<(Name, Row)> {
    let mut seen = Map::default();
    let mute: Vec<u64> = env().decls.iter().map(|d| d.as_ref().map_or(0, |d| env().binders(d.ty).iter().take(64).enumerate().fold(0, |m, (k, b)| m | ((b.1 == Bi::Inst) as u64) << k))).collect();
    env().modules.iter().flat_map(|m| m.decls.iter().map(move |&c| (m, c))).filter(|x| written(x.1)).map(|(m, c)| {
        let d = decl(c);
        let mut mark = |e: Raw, named: bool| env().mark(e, &d.levels, &[], &mut |k| if named && k == c { Some(7) } else { stands(k, &mut seen) });
        let (kind, value) = match &d.kind {
            Kind::Thm(v) => ("theorem", env().mark(*v, &d.levels, &[], &mut |k| Some(text(&plain(k))))),
            Kind::Def(v, _) | Kind::Opaque(v) => (if d.instance { "instance" } else { "definition" }, mark(*v, true)),
            Kind::Ind(i) => ("type", i.ctors.iter().fold(0u64, |h, &k| h.rotate_left(7) ^ mark(decl(k).ty, true) ^ env().binders(decl(k).ty)[i.params..].iter().fold(0u64, |h, b| h.rotate_left(5) ^ text(show(b.0))) * i.fields.is_some() as u64)),
            _ => ("axiom", 0),
        };
        let ty = env().mark(d.ty, &d.levels, &[], &mut |k| stands(k, &mut seen));
        let mut bare = |e: Raw| env().mark(e, &d.levels, &mute, &mut |k| stands(k, &mut seen));
        let bare = bare(d.ty) ^ match &d.kind { Kind::Def(v, _) | Kind::Opaque(v) => bare(*v).rotate_left(1), Kind::Ind(_) => value, _ => 0 };
        (c, Row { module: m.name.clone(), kind: kind.into(), ty, value, bare })
