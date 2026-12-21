// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In a client's exact text, closed terms that many declarations repeat become definitions. antt's kernel then reads and types each of them once.
//! A hash finds the candidates and makes their names. A name is put only for the very term that it stands for.
use crate::level::ItemId;
use crate::out::*;
use crate::trim::*;
use crate::tr::*;
use crate::util::*;
use std::hash::{Hash, Hasher};

/// A term gets a name if it has at least NODES nodes and occurs in at least PLACES declarations.
const NODES: u32 = 5;
pub const PLACES: u32 = 24;

fn h<T: Hash>(x: T) -> u64 { let mut s = std::hash::DefaultHasher::new(); x.hash(&mut s); s.finish() }
fn unmarked(o: &Out, n: AN) -> Option<A> { match n { AN::Unfold(STATED | INLINE, e) => Some(e), AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => Some(e), _ => None } }
/// For each node a hash, or 0 if it isn't closed or has other forms than calls, fields, universes and numerals, and its size as a tree.
pub fn shapes(o: &Out) -> Vec<(u64, u32)> {
    let mut r: Vec<(u64, u32)> = Vec::with_capacity(o.nodes.len());
    for &n in &o.nodes {
        let two = |r: &[(u64, u32)], k: u64, f: A, x: A| { let (f, x) = (r[f as usize], r[x as usize]); if f.0 == 0 || x.0 == 0 { (0, 0) } else { (h((k, f.0, x.0)) | 1, f.1.saturating_add(x.1).saturating_add(1)) } };
        r.push(match n {
            _ if unmarked(o, n).is_some() => r[unmarked(o, n).unwrap() as usize],
            AN::Global(g, l) if o.text(g) != "_" && !o.text(g).starts_with(|c: char| c.is_control()) => (h((o.text(g), o.text(l))) | 1, 1),
            AN::App(f, x) => two(&r, 1, f, x),
            AN::Named(f, _, l, x) => two(&r, h(o.text(l)), f, x),
            AN::Proj(x, l) if r[x as usize].0 != 0 => (h((r[x as usize].0, o.text(l))) | 1, r[x as usize].1.saturating_add(1)),
            AN::Univ(l) => (h((5, o.text(l))) | 1, 1),
            AN::Nat(k) => (h((6, o.nats[k as usize].to_string())) | 1, 1),
            _ => (0, 0),
        });
    }
    r
}
fn roots(s: &Slot) -> Vec<A> { s.binders.iter().map(|b| b.ty).chain([s.result]).chain(match &s.body { Body::Term(b) => Some(*b), _ => None }).collect() }
fn plain(s: &Slot) -> bool { !matches!(s.body, Body::Record(_) | Body::Data { .. }) && s.mutual == 0 }
/// The hashes of the closed terms in the slots, once for each slot. The walk doesn't enter a term for which `stop` is true.
pub fn found(u: &Unit, stop: &dyn Fn(u64) -> bool) -> Vec<u64> {
    let (o, mut r) = (&u.o, vec![]);
    let sh = shapes(o);
    let (mut stamp, mut at) = (vec![0u32; o.nodes.len()], 0);
    for s in u.slots.iter().filter(|s| plain(s)) {
        at += 1;
        let (mut todo, mut once): (Vec<(A, bool)>, Set<u64>) = (roots(s).into_iter().map(|a| (a, true)).collect(), Set::default());
        while let Some((a, value)) = todo.pop() {
            let n = o.n(a);
            if let Some(e) = unmarked(o, n) { todo.push((e, value)); continue }
            let (x, size) = sh[a as usize];
            if x != 0 && size >= NODES && (value || matches!(n, AN::Proj(..))) { if once.insert(x) { r.push(x) } if stop(x) { continue } }
            if std::mem::replace(&mut stamp[a as usize], at) == at { continue }
            match n { AN::App(f, y) | AN::Named(f, _, _, y) => { todo.push((f, false)); todo.push((y, true)) } n => { o.parts(n, |y| todo.push((y, true))); } }
        }
    }
    r
}
pub fn name(x: u64) -> String { format!("closed-{:012x}", x >> 16) }
/// The level parameters in the terms, sorted.
fn levels(o: &Out, roots: &[A]) -> Vec<String> {
    let (mut r, mut seen, mut todo) = (vec![], Set::default(), roots.to_vec());
    while let Some(a) = todo.pop() {
        if !seen.insert(a) { continue }
        if let AN::Global(_, l) | AN::Univ(l) = o.n(a) { r.extend(o.text(l).split([' ', ',', '(', ')']).filter(|w| w.starts_with('ℓ')).map(String::from)) }
        o.parts(o.n(a), |x| todo.push(x));
    }
    r.sort(); r.dedup();
    r
}
impl Tr {
    /// After an item's translation: a definition for each of its closed terms that has a type.
    pub fn closed_slots(&mut self) -> Vec<Slot> {
        let sh = shapes(&self.l.o);
        (0..sh.len() as A).filter(|&a| sh[a as usize].1 >= NODES).filter_map(|a| {
            let t = self.own_type(a)?;
            Some(Slot { name: String::new(), lean: String::new(), kind: "def", levels: vec![], binders: vec![], result: t, body: Body::Term(a), abbrev: true, instance: false, unfolding: vec![], mutual: 0 })
        }).collect()
    }
}
/// A definition's levels, and the item after which it stands. None: it stands in the module Closed, since it names the library alone.
