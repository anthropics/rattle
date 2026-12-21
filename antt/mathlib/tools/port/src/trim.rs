// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For a client's exact text, after all is translated: drops the codes that a declaration takes and doesn't use, from its signature and
//! from all its uses, puts an auxiliary proof in the place of its one call, and spells the connectives as the library does.
use crate::out::*;
use crate::util::*;

/// The slots of one item, with their terms.
pub struct Unit { pub o: Out, pub slots: Vec<Slot>, pub unfolds: Vec<Vec<String>>, /** the kernel's steps for the item */ pub steps: u64 }
/// For a name: which of its arguments are dropped.
pub type Dropped = Map<String, Drop>;
/// By place, and the names of those that are not explicit.
#[derive(Clone, PartialEq)]
pub struct Drop { pub at: Vec<bool>, named: Vec<String> }
impl Drop { fn has(&self, o: &Out, n: AN, k: u32) -> bool { match n { AN::Named(_, _, l, _) => self.named.iter().any(|x| x == o.text(l)), _ => self.named.is_empty() && self.at.get(k as usize).is_some_and(|&x| x) } } }

/// The terms of a slot: those of its signature, and those of its body.
fn terms(s: &mut Slot) -> Vec<&mut A> {
    let mut r: Vec<&mut A> = s.binders.iter_mut().map(|b| &mut b.ty).collect();
    r.push(&mut s.result);
    match &mut s.body { Body::Term(b) => r.push(b), Body::Record(f) => r.extend(f.iter_mut().map(|x| &mut x.2)), Body::Data { ctors, .. } => r.extend(ctors.iter_mut().map(|x| &mut x.1)), Body::Hole => {} }
    r
}
/// For each node: the global at its head, as a symbol, and its number of arguments.
fn heads(o: &Out) -> Vec<(u32, u32)> {
    let mut r: Vec<(u32, u32)> = Vec::with_capacity(o.nodes.len());
    for &n in &o.nodes { r.push(match n { AN::App(f, _) | AN::Named(f, ..) => { let h = r[f as usize]; (h.0, h.1 + 1) } AN::Global(g, _) => (g, 0),
        AN::Unfold(STATED | INLINE, e) => r[e as usize], AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => r[e as usize], _ => (NONE, 0) }) }
    r
}
/// The variables of a lemma that has its binders in its type, each with its type, and what follows them in the type and the body.
fn inner(o: &Out, s: &Slot) -> (Vec<(V, A)>, A, A) {
    let Body::Term(mut b) = s.body else { unreachable!() };
    let (mut t, mut r) = (s.result, vec![]);
    if let AN::Unfold(..INLINE, u) = o.n(t) { t = u }
    while let (AN::Pi(_, v, a, u), AN::Lam(w, c)) = (o.n(t), o.n(b)) { if v != w { break } r.push((v, a)); (t, b) = (u, c) }
    (r, t, b)
}
fn is_inner(s: &Slot) -> bool { s.kind == "aux" && s.binders.is_empty() && matches!(s.body, Body::Term(_)) }
/// Marks the applications whose argument is dropped.
pub fn gone(o: &Out, dropped: &Dropped) -> Vec<bool> {
    let h = heads(o);
    let mut seen: Map<u32, Option<&Drop>> = Map::default();
    o.nodes.iter().map(|&n| match n {
        AN::App(f, _) | AN::Named(f, ..) if h[f as usize].0 != NONE => { let (g, k) = h[f as usize]; seen.entry(g).or_insert_with(|| dropped.get(o.text(g))).is_some_and(|d| d.has(o, n, k)) }
        _ => false,
    }).collect()
}
impl Unit {
    /// Keeps only the terms that the slots reach, without the dropped binders and arguments.
    pub fn rebuild(&mut self, dropped: &Dropped) {
        let o = &mut self.o;
        for s in &mut self.slots {
            let Some(d) = dropped.get(&s.name).map(|d| &d.at) else { continue };
            if is_inner(s) {
                let (vs, mut t, mut b) = inner(o, s);
                for (k, &(v, a)) in vs.iter().enumerate().rev() { if !d.get(k).is_some_and(|&x| x) { t = o.push(AN::Pi(Mode::Explicit, v, a, t)); b = o.push(AN::Lam(v, b)) } }
                if let AN::Unfold(k @ ..INLINE, _) = o.n(s.result) { t = o.push(AN::Unfold(k, t)) }
                (s.result, s.body) = (t, Body::Term(b));
                continue;
            }
            if let Body::Data { params, .. } = &mut s.body { *params -= d.iter().filter(|&&x| x).count() }
            let mut k = 0;
            s.binders.retain(|_| { k += 1; !d[k - 1] });
        }
        let gone = gone(o, dropped);
        let mut roots: Vec<&mut A> = self.slots.iter_mut().flat_map(terms).collect();
        o.keep(&mut roots, &gone);
    }
    /// Each call in the live slots, once: the name, the number of arguments if the body may replace the call (else NONE), the levels and the calling slot.
    /// proves tells whether a name is that of a theorem.
    pub fn calls(&self, live: &dyn Fn(usize) -> bool, id: &dyn Fn(&str) -> Option<u32>, proves: &dyn Fn(&str) -> bool) -> Vec<(u32, u32, String, usize)> {
        const INFER: [&str; 11] = ["all-at", "eq-out", "and-fst", "and-snd", "iff-fst", "iff-snd", "not-at", "ex-con", "ex-out-con", "or-con", "or-out-con"];
        let (o, mut r) = (&self.o, vec![]);
        for (k, s) in self.slots.iter().enumerate() {
            if !live(k) { continue }
            // The place of a term. 0: in a type, or in data within a proof; 1: antt infers its type; 2: antt checks it against a type.
            let all: Vec<A> = terms(&mut s.clone()).into_iter().map(|x| *x).collect();
            let (open, proof) = (matches!(s.kind, "def" | "thm") && matches!(s.body, Body::Term(_)), s.kind == "thm");
            let mut todo: Vec<(A, u8)> = all.iter().enumerate().map(|(i, &a)| (a, if open && i + 1 == all.len() { 2 } else { 0 })).collect();
            let (mut seen, mut found): (Set<(A, u8)>, Map<A, (u32, u32, String, usize)>) = Default::default();
            while let Some((a, m)) = todo.pop() {
                if !seen.insert((a, m)) { continue }
                let at = |x: u8| if m == 0 { 0 } else { x };
                match o.n(a) {
                    AN::App(..) | AN::Named(..) | AN::Global(..) => {
                        let (mut h, mut xs) = (a, vec![]);
                        while let AN::App(f, x) | AN::Named(f, _, _, x) = o.n(h) { xs.push(x); h = f }
                        let AN::Global(g, l) = o.n(h) else { todo.push((h, at(1))); todo.extend(xs.iter().map(|&x| (x, if proof && m < 2 { 0 } else { at(2) }))); continue };
                        todo.extend(xs.iter().map(|&x| (x, if proof && !proves(o.text(g)) { 0 } else { at(if INFER.contains(&o.text(g)) { 1 } else { 2 }) })));
                        let Some(t) = id(o.text(g)) else { continue };
                        let vars: Set<A> = xs.iter().copied().filter(|&x| matches!(o.n(x), AN::Var(_))).collect();
                        let e = found.entry(a).or_insert((t, xs.len() as u32, o.text(l).into(), k));
                        if m < 2 || vars.len() < xs.len() { e.1 = NONE }
                    }
                    AN::Unfold(STATED | INLINE, e) => todo.push((e, m)),
                    AN::Ann(t, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => todo.extend([(t, 0), (e, m)]),
                    AN::Unfold(u, b) if u < INLINE => { r.extend(self.unfolds[u as usize].iter().filter_map(|x| id(x)).map(|t| (t, NONE, String::new(), k))); todo.push((b, at(2))) }
                    AN::Lam(_, b) | AN::Unfold(_, b) | AN::Case(_, _, b) => todo.push((b, at(2))),
                    AN::Let(_, t, e, b) => todo.extend([(t, 0), (e, at(if matches!(o.n(t), AN::Global(g, _) if o.text(g) == "_") { 1 } else { 2 })), (b, m)]),
                    AN::Ann(t, e) => todo.extend([(t, 0), (e, at(2))]),
                    AN::Record(_, xs) | AN::Tuple(xs) => todo.extend(o.lists[xs as usize].iter().map(|&x| (x, at(2)))),
                    AN::Coe(_, l) => todo.extend([(o.lists[l as usize][2], 0), (o.lists[l as usize][3], at(2))]),
                    AN::Elim(x, ms, cs) => { todo.push((x, at(1))); todo.extend(o.lists[ms as usize].iter().map(|&x| (x, 0))); todo.extend(o.lists[cs as usize].iter().map(|&x| (x, at(2)))) }
                    AN::Pi(..) | AN::Sigma(..) | AN::Raw(..) => { o.parts(o.n(a), |x| todo.push((x, 0))); }
                    n => { o.parts(n, |x| todo.push((x, at(1)))); }
                }
            }
            r.extend(found.into_values());
            r.extend(s.unfolding.iter().filter_map(|x| id(x)).map(|t| (t, NONE, String::new(), k)));
        }
        r
    }
    pub fn size(&self, k: usize) -> usize { if let Body::Term(b) = self.slots[k].body { self.o.dag_size(&[b]) } else { 0 } }
    /// The size of the slot's body, if it is a lemma that may stand in place of its call.
    pub fn movable(&self, k: usize) -> Option<usize> {
        let s = &self.slots[k];
        let (Body::Term(b), true) = (&s.body, s.kind == "thm" && s.unfolding.is_empty() && self.plain(s)) else { return None };
