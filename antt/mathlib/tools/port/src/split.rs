// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A large part of a proof becomes a lemma of its own.
use crate::base;
use crate::kernel::T;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

/// In nodes.
const LIMIT: usize = 12_000;
/// The text of a slot should be shorter.
const BYTES: usize = 900_000;
/// What antt fills in (the types of λs and records, the ends of paths) costs so many steps as there are lets in scope.
fn carried(t: &str) -> usize {
    let (mut open, mut lets, mut sum) = (vec![], 0, 0);
    for w in t.split([' ', '\n']) {
        let core = w.trim_start_matches('(');
        for _ in core.len()..w.len() { open.push(lets) }
        match core { "let" => lets += 1, "λ" | "coe" | "record" => sum += lets, _ => if core.ends_with("-con") { sum += lets } }
        for _ in core.bytes().filter(|&b| b == b')') { lets = open.pop().unwrap_or(lets) }
    }
    sum
}
/// A client's exact text has parts of twice the size: each lemma's statement costs the check.
static SCALE: LazyLock<usize> = LazyLock::new(|| 1 + crate::cases::on() as usize);
thread_local! { static NOW: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
static CHOSEN: LazyLock<std::sync::Mutex<Map<level::ItemId, usize>>> = LazyLock::new(Default::default);
/// The slots of an item, with smaller lemmas where a text is too long.
pub fn translate(t: &mut Tr, i: level::ItemId, deep: bool) -> crate::decl::Done {
    let chosen = CHOSEN.lock().unwrap().get(&i).copied();
    let mut limit = chosen.unwrap_or(LIMIT * *SCALE);
    let once = |t: &mut Tr| {
        let mut d = t.translate(i, deep);
        if d.fail.is_some() && crate::lines::on() { crate::lines::OFF.set(true); d = t.translate(i, deep); crate::lines::OFF.set(false) }
        d
    };
    // While the limit is sought, nothing is decompiled.
    let (idle, may) = (crate::dec::IDLE.get(), deep && chosen.is_none());
    let mut seeks = may && matches!(crate::env::decl(level::item_mask(i).0).kind, crate::env::Kind::Thm(v) if crate::env::env().size(v) > 20_000);
    loop {
        NOW.set(limit);
        crate::dec::IDLE.set(idle || seeks);
        let d = once(t);
        crate::dec::IDLE.set(idle);
        if !deep || chosen.is_some() || t.l.o.nodes.len() < 4000 { return if seeks && !idle { once(t) } else { d } }
        t.begin_types();
        let typed: Vec<Slot> = d.slots.iter().map(|s| if crate::stated::on() && matches!(s.kind, "thm" | "aux") { t.with_types(s) } else { s.clone() }).collect();
        let (o, unfolds, over) = (&t.l.o, &t.l.split.unfolds, std::sync::Mutex::new(0f64));
        let measure = |k: usize| {
            let (s, names) = (&typed[k], |k: u32| unfolds[k as usize].clone());
            if !matches!(s.kind, "thm" | "aux") || s.mutual != 0 { return }
            let r = attempt(|| crate::print::emit(o, s, &crate::print::Opts::new(&names))).map_or(9.0, |e| {
                ((e.sig.len() + e.term.len()) as f64 / (BYTES * *SCALE) as f64).max((carried(&e.term) as f64 / 1e7 / *SCALE as f64).sqrt())
            });
            let mut g = over.lock().unwrap();
            *g = g.max(r)
        };
        if d.slots.len() > 8 { parallel(8, d.slots.len(), || (), |_, k| measure(k)) } else { (0..d.slots.len()).for_each(measure) }
        let over = over.into_inner().unwrap();
        if limit < 300 || over <= 1.0 { CHOSEN.lock().unwrap().insert(i, limit); return if seeks && !idle { once(t) } else { d } }
        seeks = may;
        limit /= 3;
    }
}
#[derive(Default)]
pub struct Split {
    /// Nodes that were made for lemmas, or for nothing.
    gone: usize,
    /// The weight at which a part was last found too small beside its statement.
    refused: usize,
    /// The sum of the sizes of the steps that stand in place; the step that is being made; those that are lemmas.
    load: usize,
    inside: Option<(Sh, E, bool)>,
    pub steps: Map<(Sh, E, bool), (A, T)>,
    /// The same, by their closed statements.
    pub closed: Map<(Sh, bool, E, Vec<u32>), (A, Vec<bool>, T)>,
    /// The locals of terms that were walked.
    locals: Map<E, Vec<E>>,
    /// The body, which stays.
    pub whole: Option<E>,
    /// The names for Unfold.
    pub unfolds: Vec<Vec<String>>,
}
impl Out {
    pub fn dag(&self, ts: &[A]) -> usize {
        let (mut seen, mut todo) = (Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() { if a != NONE && seen.insert(a) { self.parts(self.n(a), |x| todo.push(x)); } }
        seen.len()
    }
}
impl Tr {
    pub fn weight(&self) -> usize { self.l.o.nodes.len() - self.l.split.gone }
