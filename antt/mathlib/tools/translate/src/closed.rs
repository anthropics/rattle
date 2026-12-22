


                AN::Named(f, m, l, x) => AN::Named(to[f as usize], m, l, as_value[x as usize]),
                n => o.map(n, &mut |_, x| as_value[x as usize]),
            _ => (0, 0),
            _ => return None,
            _ if unmarked(o, n).is_some() => r[unmarked(o, n).unwrap() as usize],
            AN::App(f, _) | AN::Named(f, ..) if gone.get(a) == Some(&true) => r[f as usize],
            AN::App(f, x) => AN::App(part(f)?, part(x)?),
            AN::App(f, x) => two(&r, 1, f, x),
            AN::Global(g, l) => AN::Global(text(o.text(g))?, text(o.text(l))?),
            AN::Global(g, l) if o.text(g) != "_" => (h((o.text(g), o.text(l))) | 1, 1),
            AN::Named(f, _, l, x) => two(&r, h(o.text(l)), f, x),
            AN::Named(f, m, l, x) => AN::Named(part(f)?, m, text(o.text(l))?, part(x)?),
            AN::Nat(k) => (h((6, o.nats[k as usize].to_string())) | 1, 1),
            AN::Nat(k) => AN::Nat(text(&o.nats[k as usize].to_string())?),
            AN::Proj(x, l) => AN::Proj(part(x)?, text(o.text(l))?),
            AN::Proj(x, l) if r[x as usize].0 != 0 => (h((r[x as usize].0, o.text(l))) | 1, r[x as usize].1.saturating_add(1)),
            AN::Univ(l) => (h((5, o.text(l))) | 1, 1),
            AN::Univ(l) => AN::Univ(text(o.text(l))?),
            as_value[a] = to[a];
            for b in &mut s.binders { b.ty = as_value[b.ty as usize] }
            if !stamp[a] { continue }
            if !wanted.contains(&x) || seen.contains(&x) { continue }
            if let Body::Term(b) = &mut s.body { *b = if whole.contains(b) { to[*b as usize] } else { as_value[*b as usize] } }
            if let Some(e) = unmarked(o, n) { todo.push((e, value)); continue }
            if let Some(x) = named(a, n) { let (g, l) = (o.sym(&name(x)), o.sym(&entries.by_hash[&x].levels)); as_value[a] = o.push(AN::Global(g, l)) }
            if m != n { to[a] = o.push(m) }
            if std::mem::replace(&mut stamp[a as usize], at) == at { continue }
            if x != 0 && size >= NODES && (value || matches!(n, AN::Proj(..))) { if once.insert(x) { r.push(x) } if stop(x) { continue } }
            let (mut r, mut seen, mut todo) = (vec![], Set::default(), vec![b]);
            let (x, size) = sh[a as usize];
            let m = match n {
            let n = o.n(a);
            let n = o.nodes[a];
            let Some(t) = self.own_type(a as A) else { continue };
            match n { AN::App(f, y) | AN::Named(f, _, _, y) => { todo.push((f, false)); todo.push((y, true)) } n => { o.parts(n, |y| todo.push((y, true))); } }
            r
            r.push((x, Slot { name: name(x), lean: String::new(), kind: "def", levels: vec![], binders: vec![], result: t, body: Body::Term(a as A), abbrev: true, unfolding: vec![], mutual: 0 }));
            s.result = as_value[s.result as usize];
            seen.insert(x);
            while let Some(a) = todo.pop() { if let Some(e) = unmarked(o, o.n(a)) { todo.push(e) } else if seen.insert(a) { if let AN::Global(g, _) = o.n(a) { r.push(o.text(g).to_string()) } o.parts(o.n(a), |x| todo.push(x)); } }
            };
        (levels(o, &[b, s.result]) == s.levels).then(|| {
        // to has each node with names put for its parts, and as_value has the node's own name if it has one. The head of a named argument needs the first.
        at += 1;
        at.into_iter().map(|t| self.of_term.get(&t?).copied()).collect()
        for &n in &o.nodes { at.push(match unmarked(o, n) { Some(e) => at[e as usize], None => Self::moved(o, n, |x| at[x as usize], |s| self.terms.known_sym(s)).and_then(|n| self.terms.known(n)) }) }
        for (a, &(x, _)) in sh.iter().enumerate() {
        for a in 0..stamp.len() {
        for s in self.slots.iter_mut().filter(|s| plain(s)) {
        if !seen.insert(a) { continue }
        if crate::names::is_global(&name(x)) || !self.names.insert(name(x)) { return }
        if let AN::Global(_, l) | AN::Univ(l) = o.n(a) { r.extend(o.text(l).split([' ', ',', '(', ')']).filter(|w| !w.is_empty() && !w.starts_with(|c: char| c.is_ascii_digit() || c == '+' || c == '⊔')).map(String::from)) }
        if let Some(&r) = done.get(&a) { return r }
        if let Some(e) = unmarked(o, o.n(a)) { return self.copy(o, e, done) }
        let (mut r, mut seen) = (vec![], Set::default());
        let (mut stamp, mut todo) = (vec![false; o.nodes.len()], self.slots.iter().filter(|s| plain(s)).flat_map(roots).collect::<Vec<A>>());
        let (mut todo, mut once): (Vec<(A, bool)>, Set<u64>) = (roots(s).into_iter().map(|a| (a, true)).collect(), Set::default());
        let (o, s) = (&self.o, &mut self.slots[k]);
        let Body::Term(b) = s.body else { unreachable!() };
        let found = entries.find(o);
        let mut as_value = to.clone();
        let mut at: Vec<Option<A>> = Vec::with_capacity(o.nodes.len());
        let mut to: Vec<A> = (0..o.nodes.len() as A).collect();
        let n = Self::moved(o, o.n(a), |x| Some(done[&x]), |s| Some(self.terms.sym(s))).unwrap();
        let named = |a: usize, n: AN| found[a].filter(|x| matches!(n, AN::App(..) | AN::Named(..) | AN::Proj(..)) && entries.by_hash[x].after != here);
        let o = &mut self.o;
        let sh = shapes(&self.l.o, &gone(&self.l.o, dropped));
        let t = self.copy(o, a, &mut Map::default());
        let two = |r: &[(u64, u32)], k: u64, f: A, x: A| { let (f, x) = (r[f as usize], r[x as usize]); if f.0 == 0 || x.0 == 0 { (0, 0) } else { (h((k, f.0, x.0)) | 1, f.1.saturating_add(x.1).saturating_add(1)) } };
        let whole: Set<A> = self.slots.iter().filter_map(|s| match s.body { Body::Term(b) if s.name.starts_with("closed-") => Some(b), _ => None }).collect();
        o.parts(o.n(a), |x| todo.push(x));
        o.parts(o.n(a), |x| { let r = self.copy(o, x, done); done.insert(x, r); });
        r
        r.push(match n {
        s.levels = levels(o, &[b]);
        self.by_hash.insert(x, e);
        self.of_term.insert(t, x);
        self.rebuild(&Dropped::default());
        self.terms.mk(n)
        Some(match n {
        while let Some((a, value)) = todo.pop() {
        while let Some(a) = todo.pop() { if !std::mem::replace(&mut stamp[a as usize], true) { o.parts(o.n(a), |x| todo.push(x)); } }
        }
        }
        }
        }
        })
        })
        });
    /// Adds the term a, unless its name is taken.
    /// After an item's translation: definitions for its closed terms with these hashes.
    /// For each node of o, the definition whose term it is.
    /// Gives slot k the levels of its body, and returns the globals in the body. None if the type has other levels.
    /// Replaces closed terms by their names, except the body that defines a name and the terms that are defined after the item `here`.
    /// The node n over the arena's nodes and texts. None if it has another form, or a part that `part` or `text` doesn't give.
    fn copy(&mut self, o: &Out, a: A, done: &mut Map<A, A>) -> A {
    fn find(&self, o: &Out) -> Vec<Option<u64>> {
    fn moved(o: &Out, n: AN, mut part: impl FnMut(A) -> Option<A>, mut text: impl FnMut(&str) -> Option<Sym>) -> Option<AN> {
    for (a, &n) in o.nodes.iter().enumerate() {
    for s in u.slots.iter().filter(|s| plain(s)) {
    let (mut r, mut seen, mut todo) = (vec![], Set::default(), roots.to_vec());
    let (mut stamp, mut at) = (vec![0u32; o.nodes.len()], 0);
    let (o, mut r) = (&u.o, vec![]);
    let mut r: Vec<(u64, u32)> = Vec::with_capacity(o.nodes.len());
    let sh = shapes(o, &[]);
    pub fn add(&mut self, x: u64, e: Entry, o: &Out, a: A) {
    pub fn closed_slots(&mut self, wanted: &Set<u64>, dropped: &Dropped) -> Vec<(u64, Slot)> {
    pub fn name_closed(&mut self, entries: &Entries, here: ItemId) {
    pub fn settle(&mut self, k: usize) -> Option<Vec<String>> {
    r
    r
    r
    r.sort(); r.dedup();
    while let Some(a) = todo.pop() {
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A hash finds the candidates and makes their names. A name is put only for the very term that it stands for.
//! Closed terms that many declarations repeat become definitions. antt's kernel then reads and types each of them once.
/// A definition's levels, and the item after which it stands.
/// A term gets a name if it has at least NODES nodes and occurs in at least PLACES declarations.
/// For each node a hash, or 0 if it isn't closed or has other forms than calls, fields, universes and numerals, and its size as a tree.
/// gone marks the applications whose argument is dropped.
/// The definitions by hash, their terms in one arena, and the hash of each term there.
/// The hashes of the closed terms in the slots, once for each slot. The walk doesn't enter a term for which `stop` is true.
/// The level parameters in the terms, sorted.
const NODES: u32 = 5;
fn h<T: Hash>(x: T) -> u64 { let mut s = FixedHasher::default(); x.hash(&mut s); s.finish() }
fn levels(o: &Out, roots: &[A]) -> Vec<String> {
fn plain(s: &Slot) -> bool { !matches!(s.body, Body::Record(_) | Body::Data { .. }) && s.mutual == 0 }
fn roots(s: &Slot) -> Vec<A> { s.binders.iter().map(|b| b.ty).chain([s.result]).chain(match &s.body { Body::Term(b) => Some(*b), _ => None }).collect() }
fn unmarked(o: &Out, n: AN) -> Option<A> { match n { AN::Unfold(STATED | INLINE, e) => Some(e), AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => Some(e), _ => None } }
impl Entries {
impl Tr {
impl Unit {
pub const PLACES: u32 = 24;
pub fn found(u: &Unit, stop: &dyn Fn(u64) -> bool) -> Vec<u64> {
pub fn name(x: u64) -> String { format!("closed-{:012x}", x >> 16) }
pub fn shapes(o: &Out, gone: &[bool]) -> Vec<(u64, u32)> {
pub struct Entries { pub by_hash: Map<u64, Entry>, terms: Out, of_term: Map<A, u64>, names: Set<String> }
pub struct Entry { pub levels: String, pub after: ItemId }
use crate::level::ItemId;
use crate::out::*;
use crate::prune::*;
use crate::tr::*;
use crate::util::*;
use std::hash::{Hash, Hasher};
}
}
}
}
}
}
