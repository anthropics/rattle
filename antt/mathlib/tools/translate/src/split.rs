

            && attempt(|| crate::print::emit(&t.l.o, s, &opts)).map_or(true, |e| e.sig.len() + e.term.len() > BYTES || fill_cost(&e.term) > FILL);
            (r, result) = (rs.pop().unwrap(), rs.pop().unwrap());
            bs.push((self.v(x, false), tys[i]));
            for (&x, c) in xs.iter().zip(codes) { for code in [false, true] { if !code || c { let v = self.var(x, code); f = self.l.o.app(f, v) } } }
            for (x, t) in bs.iter_mut().zip(rs) { x.1 = t }
            if codes[i] { bs.push((self.v(x, true), self.local_ty(x, true))) }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            let (mut g, mut args) = (f, Set::default());
            let (r, tr) = self.make_lemma(r, h, p, if enc { EL } else { s }, tr, from, None);
            let AN::App(f, _) = self.l.o.n(r) else { unreachable!() };
            let codes = xs.iter().map(|&x| self.cx.tag(x) == UNBUNDLED && { let c = self.var(x, true); args.contains(&c) }).collect();
            let mut rs: Vec<A> = bs.iter().map(|b| b.1).chain([result, r]).collect();
            let tr = self.cx.take(m);
            return (r, t);
            return Some(self.l.o.app(f, t));
            return Some(self.l.o.app(f, t));
            self.cx.drop_to(m);
            self.cx.push(tr);
            self.cx.push(tr);
            self.l.split.closed.insert(key, (g, codes, tr));
            self.l.split.gone += self.l.o.nodes.len() - before;
            self.l.split.load = load;
            self.l.split.refused = w;
            self.l.split.steps.insert((s, p, enc), (f, tr));
            self.l.split.steps.insert((s, p, enc), (f, tr));
            self.state_all(&mut rs, Some(&[]));
            while let AN::App(u, x) = self.l.o.n(g) { args.insert(x); g = u }
        (self.l.o.apps(f, &args), extra)
        for (i, &x) in xs.iter().enumerate() {
        for _ in core.bytes().filter(|&b| b == b')') { lets = open.pop().unwrap_or(lets) }
        for _ in core.len()..w.len() { open.push(lets) }
        for i in stated { if !needs.contains(&i) { needs.push(i) } }
        if !both { ty = self.state_types(ty, Some(&stated)) }
        if !matches!(self.shape(s), Shape::Ex(_) | Shape::Pi(..) | Shape::And(..) | Shape::Or(..) | Shape::Iff(..)) { return None }
        if !shut.is_empty() { self.l.split.unfolds.push(shut); ty = self.l.o.mk(AN::Unfold(self.l.split.unfolds.len() as u32 - 1, ty)) }
        if (self.l.o.tree_size(form) as usize) < limit / 8 { return None }
        if both {
        if chosen.is_some() || t.l.o.nodes.len() < 4000 { return d }
        if d.fail.is_some() && crate::lines::on() { crate::lines::OFF.set(true); d = t.translate(i, true); crate::lines::OFF.set(false) }
        if let Some(&(f, tr)) = self.l.split.steps.get(&(s, p, enc)) { self.cx.push(tr); return Some(self.l.o.app(f, t)) }
        if let Some((mut f, codes, tr)) = self.l.split.closed.get(&key).cloned() {
        if limit < 300 || !d.slots.iter().any(long) { CHOSEN.lock().unwrap().insert(i, limit); return d }
        if limit >= FIRST_LIMIT || self.open.is_none() || self.l.split.whole.is_none() || !self.l.in_proof || self.l.split.inside == Some((s, p, enc)) { return None }
        if self.l.split.load - load >= limit {
        if self.open.is_none() || !self.l.in_proof || w < self.l.split.refused * 3 / 2 || self.l.split.whole == Some(e) { return (r, t) }
        if size < limit { self.l.split.refused = w; return (r, t) }
        if size.is_some_and(|size| self.l.o.dag_size(&all) * 2 > size) {
        if w < limit / 2 { if w < 100 { self.l.split.refused = 0 } return (r, t) }
        let (m, before) = (self.cx.mark(), self.l.o.nodes.len());
        let (m, from, load) = (self.cx.mark(), self.weight(), self.l.split.load);
        let (mut bs, mut result) = (vec![], result);
        let (mut xs, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
        let (name, levels) = (base::item_name(item, &format!("aux{}", self.l.aux.len() + 1)), level::level_params(item));
        let (stated, mut needs) = (self.items_of(extra), self.items_of(t));
        let (t, stated) = (self.cx.take(m2), self.cx.squash(m));
        let (v, low) = (self.v(h, false), self.cx.level(h) * 2);
        let (w, limit) = (self.weight() - from, LIMIT.get());
        let all = [&tys[..], &[result]].concat();
        let args: Vec<A> = vs.iter().map(|&v| self.l.o.var(v)).collect();
        let body = self.l.o.lams(&vs, r);
        let both = [t, stated].iter().all(|&t| { let all = self.items_of(t); self.line(&all).is_empty() });
        let codes = self.codes_in(&xs, &[&all[..], &[r]].concat());
        let core = w.trim_start_matches('(');
        let extra = self.cx.take(m);
        let f = self.l.o.global(&name, &levels.join(", "));
        let form = self.form_ty(s, p);
        let h = self.fresh_over(u32::MAX, p, proof_tag(if enc { s } else { EL }), &[p], t);
        let hv = self.var(h, false);
        let item = self.l.item;
        let key = (s, enc, self.cx.bind(Pi, &xs, p), xs.iter().map(|&x| self.cx.tag(x)).collect::<Vec<u32>>());
        let limit = LIMIT.get();
        let long = |s: &Slot| matches!(s.kind, "thm" | "aux")
        let m2 = self.cx.mark();
        let m2 = self.cx.mark();
        let mut d = t.translate(i, true);
        let mut r = if both { r } else { self.state_types(r, None) };
        let mut ty = bs.iter().rev().fold(result, |b, &(v, a)| self.l.o.mk(AN::Pi(v, a, b)));
        let opts = crate::print::Opts::new(&unfolds);
        let outer = self.l.split.inside.replace((s, p, enc));
        let r = self.across(hv, s, p, enc);
        let r = self.wrap(r);
        let result = self.form_ty(s, p);
        let shut = self.line(&stated);
        let size = self.l.o.dag_size(&[r]);
        let t = self.cx.take(m2);
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let unfolding = self.line(&needs);
        let unfolds = |k: u32| t.l.split.unfolds[k as usize].clone();
        let vs: Vec<V> = bs.iter().map(|b| b.0).collect();
        let w = self.weight() - from;
        let xs = self.free_locals(&[e, p]);
        let xs = self.free_locals(&[p]);
        limit /= 3;
        LIMIT.set(limit);
        match core { "let" => lets += 1, "λ" | "coe" | "record" => sum += lets, _ => if core.ends_with("-con") { sum += lets } }
        self.cx.drop_to(m);
        self.cx.push(t);
        self.cx.push(t);
        self.l.aux.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: vec![], result: ty, body: Body::Term(body), abbrev: false, unfolding, mutual: 0 });
        self.l.split.gone += self.weight() - from;
        self.l.split.inside = outer;
        self.l.split.load += self.l.o.dag_size(&[form]);
        self.l.split.refused = 0;
        self.make_lemma(r, e, p, s, t, from, Some(size))
        Some(self.named_term(t, if enc { s } else { EL }, p, |tr, t| tr.l.o.subst(r, &[(v, t)].into_iter().collect(), low, &mut Map::default())))
        while let Some(e) = todo.pop() {
        xs
        xs.sort_by_key(|&x| self.cx.level(x));
        }
        }
        }
        }
        }
        }
    /// As split. If r's size is given, r stays where the statement would be more than half as large.
    /// Gives r and t, or the use of a new lemma and its trace.
    /// r, the translation of e, proves p in the shape s with the trace t, and the weight was `from` before r was made.
    /// The locals in es and in their types, outermost first.
    /// The names for AN::Unfold, by its key.
    /// The number of nodes made so far for what stays in the item's own text.
    /// The number of nodes that went into lemmas or were made in vain.
    /// The same lemmas by their closed statements, each with the locals whose codes it takes.
    /// The step of Tr::across on the proof t. Below FIRST_LIMIT, a long step becomes a lemma that all its uses share.
    /// The step that is being made.
    /// The steps that became lemmas, each as the lemma at its locals.
    /// The total size of the statements of the steps (see long_step) that were left in place.
    /// The weight of the last part that was left in place. The next try waits for a part that weighs half as much again.
    /// The whole proof, if the item is a theorem. It doesn't become a lemma.
    fn free_locals(&self, es: &[E]) -> Vec<E> {
    fn make_lemma(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize, size: Option<usize>) -> (A, T) {
    for w in t.split([' ', '\n']) {
    gone: usize,
    inside: Option<(Sh, E, bool)>,
    let (mut open, mut lets, mut sum) = (vec![], 0, 0);
    let chosen = CHOSEN.lock().unwrap().get(&i).copied();
    let mut limit = chosen.unwrap_or(FIRST_LIMIT);
    load: usize,
    loop {
    pub closed: Map<(Sh, bool, E, Vec<u32>), (A, Vec<bool>, T)>,
    pub fn long_step(&mut self, t: A, s: Sh, p: E, enc: bool) -> Option<A> {
    pub fn split(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize) -> (A, T) {
    pub fn weight(&self) -> usize { self.l.o.nodes.len() - self.l.split.gone }
    pub steps: Map<(Sh, E, bool), (A, T)>,
    pub unfolds: Vec<Vec<String>>,
    pub whole: Option<E>,
    refused: usize,
    sum
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cuts large proofs into lemmas while tr.rs translates them, so that antt can check each part in little time and memory.
//! run.rs translates each item through `translate` here, which tries again with smaller parts if the text is still too long.
/// A part of this many nodes becomes a lemma at the first try.
/// A slot is too long if its text, or its fill_cost, passes these.
/// An estimate of antt's work on what the text leaves out (the types of λs and records, the ends of paths).
/// Each such place costs one step for each let in scope.
/// The limit that served for an item, for its next translation.
/// The slots of an item. If the translation fails, it is tried again without the rules of lines.rs.
const BYTES: usize = 900_000;
const FILL: usize = 10_000_000;
const FIRST_LIMIT: usize = 12_000;
fn fill_cost(t: &str) -> usize {
impl Tr {
pub fn translate(t: &mut Tr, i: level::ItemId) -> crate::decl::Done {
pub struct Split {
static CHOSEN: LazyLock<std::sync::Mutex<Map<level::ItemId, usize>>> = LazyLock::new(Default::default);
thread_local! { static LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
use crate::base;
use crate::kernel::T;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;
}
}
}
}
