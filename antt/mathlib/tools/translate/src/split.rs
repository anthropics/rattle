// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cuts large proofs into lemmas while tr.rs translates them, so that antt can check each part in little time and memory.
//! run.rs translates each item through `translate` here, which tries again with smaller parts if the text is still too long.
use crate::base;
use crate::kernel::T;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

/// A part of this many nodes becomes a lemma at the first try.
const FIRST_LIMIT: usize = 12_000;
/// A slot is too long if its text, or its fill_cost, passes these.
const BYTES: usize = 900_000;
const FILL: usize = 10_000_000;
/// An estimate of antt's work on what the text leaves out (the types of λs and records, the ends of paths).
/// Each such place costs one step for each let in scope.
fn fill_cost(t: &str) -> usize {
    let (mut open, mut lets, mut sum) = (vec![], 0, 0);
    for w in t.split([' ', '\n']) {
        let core = w.trim_start_matches('(');
        for _ in core.len()..w.len() { open.push(lets) }
        match core { "let" => lets += 1, "λ" | "coe" | "record" => sum += lets, _ => if core.ends_with("-con") { sum += lets } }
        for _ in core.bytes().filter(|&b| b == b')') { lets = open.pop().unwrap_or(lets) }
    }
    sum
}
thread_local! { static LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
/// The limit that served for an item, for its next translation.
static CHOSEN: LazyLock<std::sync::Mutex<Map<level::ItemId, usize>>> = LazyLock::new(Default::default);
/// The slots of an item. If the translation fails, it is tried again without the rules of lines.rs.
pub fn translate(t: &mut Tr, i: level::ItemId) -> crate::decl::Done {
    let chosen = CHOSEN.lock().unwrap().get(&i).copied();
    let mut limit = chosen.unwrap_or(FIRST_LIMIT);
    loop {
        LIMIT.set(limit);
        let mut d = t.translate(i, true);
        if d.fail.is_some() && crate::lines::on() { crate::lines::OFF.set(true); d = t.translate(i, true); crate::lines::OFF.set(false) }
        if chosen.is_some() || t.l.o.nodes.len() < 4000 { return d }
        let unfolds = |k: u32| t.l.split.unfolds[k as usize].clone();
        let opts = crate::print::Opts::new(&unfolds);
        let long = |s: &Slot| matches!(s.kind, "thm" | "aux")
            && attempt(|| crate::print::emit(&t.l.o, s, &opts)).map_or(true, |e| e.sig.len() + e.term.len() > BYTES || fill_cost(&e.term) > FILL);
        if limit < 300 || !d.slots.iter().any(long) { CHOSEN.lock().unwrap().insert(i, limit); return d }
        limit /= 3;
    }
}
#[derive(Default)]
pub struct Split {
    /// The number of nodes that went into lemmas or were made in vain.
    gone: usize,
    /// The weight of the last part that was left in place. The next try waits for a part that weighs half as much again.
    refused: usize,
    /// The total size of the statements of the steps (see long_step) that were left in place.
    load: usize,
    /// The step that is being made.
    inside: Option<(Sh, E, bool)>,
    /// The steps that became lemmas, each as the lemma at its locals.
    pub steps: Map<(Sh, E, bool), (A, T)>,
    /// The same lemmas by their closed statements, each with the locals whose codes it takes.
    pub closed: Map<(Sh, bool, E, Vec<u32>), (A, Vec<bool>, T)>,
    /// The whole proof, if the item is a theorem. It doesn't become a lemma.
    pub whole: Option<E>,
    /// The names for AN::Unfold, by its key.
    pub unfolds: Vec<Vec<String>>,
}
impl Tr {
    /// The number of nodes made so far for what stays in the item's own text.
    pub fn weight(&self) -> usize { self.l.o.nodes.len() - self.l.split.gone }
    /// r, the translation of e, proves p in the shape s with the trace t, and the weight was `from` before r was made.
    /// Gives r and t, or the use of a new lemma and its trace.
    pub fn split(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize) -> (A, T) {
        let (w, limit) = (self.weight() - from, LIMIT.get());
        if w < limit / 2 { if w < 100 { self.l.split.refused = 0 } return (r, t) }
        if self.open.is_none() || !self.l.in_proof || w < self.l.split.refused * 3 / 2 || self.l.split.whole == Some(e) { return (r, t) }
        let size = self.l.o.dag_size(&[r]);
        if size < limit { self.l.split.refused = w; return (r, t) }
        self.make_lemma(r, e, p, s, t, from, Some(size))
    }
    /// The step of Tr::across on the proof t. Below FIRST_LIMIT, a long step becomes a lemma that all its uses share.
    pub fn long_step(&mut self, t: A, s: Sh, p: E, enc: bool) -> Option<A> {
        let limit = LIMIT.get();
        if limit >= FIRST_LIMIT || self.open.is_none() || self.l.split.whole.is_none() || !self.l.in_proof || self.l.split.inside == Some((s, p, enc)) { return None }
        if !matches!(self.shape(s), Shape::Ex(_) | Shape::Pi(..) | Shape::And(..) | Shape::Or(..) | Shape::Iff(..)) { return None }
        if let Some(&(f, tr)) = self.l.split.steps.get(&(s, p, enc)) { self.cx.push(tr); return Some(self.l.o.app(f, t)) }
        let form = self.form_ty(s, p);
        if (self.l.o.tree_size(form) as usize) < limit / 8 { return None }
        let xs = self.free_locals(&[p]);
        let key = (s, enc, self.cx.bind(Pi, &xs, p), xs.iter().map(|&x| self.cx.tag(x)).collect::<Vec<u32>>());
        if let Some((mut f, codes, tr)) = self.l.split.closed.get(&key).cloned() {
