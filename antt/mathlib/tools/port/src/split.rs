

                ((e.sig.len() + e.term.len()) as f64 / (BYTES * *SCALE) as f64).max((carried(&e.term) as f64 / 1e7 / *SCALE as f64).sqrt())
            *g = g.max(r)
            bs.push((self.v(x, false), tys[i]));
            for (&x, c) in xs.iter().zip(codes) { for code in [false, true] { if !code || c { let v = self.var(x, code); f = self.l.o.app(f, v) } } }
            if !matches!(s.kind, "thm" | "aux") || s.mutual != 0 { return }
            if codes[i] { bs.push((self.v(x, true), self.local_ty(x, true))) }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
            if let Some(ys) = self.l.split.locals.get(&e) { todo.extend(ys); continue }
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            let (mut g, mut args) = (f, Set::default());
            let (r, tr) = self.make_lemma(r, h, p, if enc { EL } else { s }, tr, from, usize::MAX);
            let (s, names) = (&typed[k], |k: u32| unfolds[k as usize].clone());
            let AN::App(f, _) = self.l.o.n(r) else { unreachable!() };
            let codes = xs.iter().map(|&x| self.cx.tag(x) == UNBUNDLED && { let c = self.var(x, true); args.contains(&c) }).collect();
            let mut g = over.lock().unwrap();
            let r = attempt(|| crate::print::emit(o, s, &crate::print::Opts::new(&names))).map_or(9.0, |e| {
            let tr = self.cx.take(m);
            return Some(self.l.o.app(f, t));
            return Some(self.l.o.app(f, t));
            self.cx.push(tr);
            self.cx.push(tr);
            self.l.split.closed.insert(key, (g, codes, tr));
            self.l.split.load = load;
            self.l.split.steps.insert((s, p, enc), (f, tr));
            self.l.split.steps.insert((s, p, enc), (f, tr));
            while let AN::App(u, x) = self.l.o.n(g) { args.insert(x); g = u }
            });
        (self.l.o.apps(f, &args), extra)
        crate::dec::IDLE.set(idle || seeks);
        crate::dec::IDLE.set(idle);
        d
        for (i, &x) in xs.iter().enumerate() {
        for _ in core.bytes().filter(|&b| b == b')') { lets = open.pop().unwrap_or(lets) }
        for _ in core.len()..w.len() { open.push(lets) }
        for i in stated { if !needs.contains(&i) { needs.push(i) } }
        if !deep || chosen.is_some() || t.l.o.nodes.len() < 4000 { return if seeks && !idle { once(t) } else { d } }
        if !matches!(self.cx.n(e), Local(..)) { self.l.split.locals.insert(e, own); }
        if !matches!(self.shape(s), Shape::Ex(_) | Shape::Pi(..) | Shape::And(..) | Shape::Or(..) | Shape::Iff(..)) { return None }
        if !shut.is_empty() { self.l.split.unfolds.push(shut); ty = self.l.o.mk(AN::Unfold(self.l.split.unfolds.len() as u32 - 1, ty)) }
        if (self.l.o.tree(form) as usize) < limit / 8 { return None }
        if d.fail.is_some() && crate::lines::on() { crate::lines::OFF.set(true); d = t.translate(i, deep); crate::lines::OFF.set(false) }
        if d.slots.len() > 8 { parallel(8, d.slots.len(), || (), |_, k| measure(k)) } else { (0..d.slots.len()).for_each(measure) }
        if let Some(&(f, tr)) = self.l.split.steps.get(&(s, p, enc)) { self.cx.push(tr); return Some(self.l.o.app(f, t)) }
        if let Some((mut f, codes, tr)) = self.l.split.closed.get(&key).cloned() {
        if limit < 300 || over <= 1.0 { CHOSEN.lock().unwrap().insert(i, limit); return if seeks && !idle { once(t) } else { d } }
        if limit == 0 || limit >= LIMIT || self.open.is_none() || self.l.split.whole.is_none() || !self.l.in_proof || self.l.dec.on || self.l.sites.frozen || self.l.split.inside == Some((s, p, enc)) { return None }
        if limit == 0 || self.open.is_none() || !self.l.in_proof || self.l.dec.on || self.l.sites.frozen || w < self.l.split.refused * 3 / 2 || self.l.split.whole == Some(e) { return (r, t) }
        if self.l.split.load - load >= limit {
        if size != usize::MAX && self.l.o.dag(&all) * 2 > size { self.cx.drop_to(m); self.l.split.gone += self.l.o.nodes.len() - before; self.l.split.refused = w; return (r, t) }
        if size < limit { self.l.split.refused = w; return (r, t) }
        if w < limit / 2 { if w < 100 { self.l.split.refused = 0 } return (r, t) }
        let (m, before) = (self.cx.mark(), self.l.o.nodes.len());
        let (m, from, load) = (self.cx.mark(), self.weight(), self.l.split.load);
        let (mut seen, mut todo) = (Set::default(), ts.to_vec());
        let (mut xs, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
        let (name, levels) = (base::item_name(item, &format!("aux{}", self.l.aux.len() + 1)), self.levels_over(&xs));
        let (o, unfolds, over) = (&t.l.o, &t.l.split.unfolds, std::sync::Mutex::new(0f64));
        let (stated, mut needs) = (self.items_of(extra), self.items_of(t));
        let (v, low) = (self.v(h, false), self.cx.level(h) * 2);
        let (w, limit) = (self.weight() - from, NOW.get());
        let all = [&tys[..], &[result]].concat();
        let args: Vec<A> = vs.iter().map(|&v| self.l.o.var(v)).collect();
        let body = self.l.o.lams(&vs, r);
        let codes = self.codes_in(&xs, &[&all[..], &[r]].concat());
        let core = w.trim_start_matches('(');
        let d = once(t);
        let extra = self.cx.take(m);
        let f = self.l.o.global(&name, &levels.join(", "));
        let form = self.form_ty(s, p);
        let h = self.fresh_over(u32::MAX, p, proof_tag(if enc { s } else { EL }), &[p], t);
        let hv = self.var(h, false);
        let item = self.l.item;
        let key = (s, enc, self.cx.bind(Pi, &xs, p), xs.iter().map(|&x| self.cx.tag(x)).collect::<Vec<u32>>());
        let limit = NOW.get();
        let m2 = self.cx.mark();
        let measure = |k: usize| {
        let mut bs = vec![];
        let mut d = t.translate(i, deep);
        let mut ty = bs.iter().rev().fold(result, |b, &(v, a)| self.l.o.mk(AN::Pi(Mode::Explicit, v, a, b)));
        let outer = self.l.split.inside.replace((s, p, enc));
        let over = over.into_inner().unwrap();
        let own = self.free_locals(&[e]);
        let r = self.across(hv, s, p, enc);
        let r = self.wrap(r);
        let result = self.form_ty(s, p);
        let shut = self.line(&stated);
        let size = self.l.o.dag(&[r]);
        let t = self.cx.take(m2);
        let typed: Vec<Slot> = d.slots.iter().map(|s| if crate::stated::on() && matches!(s.kind, "thm" | "aux") { t.with_types(s) } else { s.clone() }).collect();
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let unfolding = self.line(&needs);
        let vs: Vec<V> = bs.iter().map(|b| b.0).collect();
        let w = self.weight() - from;
        let xs = self.free_locals(&[&own[..], &[p]].concat());
        let xs = self.free_locals(&[p]);
        limit /= 3;
        match core { "let" => lets += 1, "λ" | "coe" | "record" => sum += lets, _ => if core.ends_with("-con") { sum += lets } }
        NOW.set(limit);
        seeks = may;
        seen.len()
        self.cx.push(t);
        self.l.aux.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: vec![], result: ty, body: Body::Term(body), abbrev: false, instance: false, unfolding, mutual: 0 });
        self.l.split.gone += self.weight() - from;
        self.l.split.inside = outer;
        self.l.split.load += self.l.o.dag(&[form]);
        self.l.split.refused = 0;
        self.make_lemma(r, e, p, s, t, from, size)
        Some(self.named_term(t, if enc { s } else { EL }, p, |tr, t| tr.l.o.subst(r, &[(v, t)].into_iter().collect(), low, &mut Map::default())))
        t.begin_types();
        while let Some(a) = todo.pop() { if a != NONE && seen.insert(a) { self.parts(self.n(a), |x| todo.push(x)); } }
        while let Some(e) = todo.pop() {
        xs
        xs.sort_by_key(|&x| self.cx.level(x));
        }
        }
        }
        }
        };
    // While the limit is sought, nothing is decompiled.
    /// A long step between El and the shape s, where the item is being cut smaller: a lemma that all its uses share.
    /// Nodes that were made for lemmas, or for nothing.
    /// r proves p in the shape s, its check needs t, and the weight was 'from' before it was made. Gives the term and its needs.
    /// The body, which stays.
    /// The locals of terms that were walked.
    /// The names for Unfold.
    /// The same, by their closed statements.
    /// The sum of the sizes of the steps that stand in place; the step that is being made; those that are lemmas.
    /// The weight at which a part was last found too small beside its statement.
    fn make_lemma(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize, size: usize) -> (A, T) {
    for w in t.split([' ', '\n']) {
    gone: usize,
    inside: Option<(Sh, E, bool)>,
    let (idle, may) = (crate::dec::IDLE.get(), deep && chosen.is_none());
    let (mut open, mut lets, mut sum) = (vec![], 0, 0);
    let chosen = CHOSEN.lock().unwrap().get(&i).copied();
    let mut limit = chosen.unwrap_or(LIMIT * *SCALE);
    let mut seeks = may && matches!(crate::env::decl(level::item_mask(i).0).kind, crate::env::Kind::Thm(v) if crate::env::env().size(v) > 20_000);
    let once = |t: &mut Tr| {
    load: usize,
    locals: Map<E, Vec<E>>,
    loop {
    pub closed: Map<(Sh, bool, E, Vec<u32>), (A, Vec<bool>, T)>,
    pub fn dag(&self, ts: &[A]) -> usize {
    pub fn free_locals(&self, es: &[E]) -> Vec<E> {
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
    }
    };
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A large part of a proof becomes a lemma of its own.
/// A client's exact text has parts of twice the size: each lemma's statement costs the check.
/// In nodes.
/// The slots of an item, with smaller lemmas where a text is too long.
/// The text of a slot should be shorter.
/// What antt fills in (the types of λs and records, the ends of paths) costs so many steps as there are lets in scope.
const BYTES: usize = 900_000;
const LIMIT: usize = 12_000;
fn carried(t: &str) -> usize {
impl Out {
impl Tr {
pub fn translate(t: &mut Tr, i: level::ItemId, deep: bool) -> crate::decl::Done {
pub struct Split {
static CHOSEN: LazyLock<std::sync::Mutex<Map<level::ItemId, usize>>> = LazyLock::new(Default::default);
static SCALE: LazyLock<usize> = LazyLock::new(|| 1 + crate::cases::on() as usize);
thread_local! { static NOW: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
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
}
