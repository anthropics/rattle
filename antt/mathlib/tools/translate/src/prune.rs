


                            if g == NONE || !seen.entry(g).or_insert_with(|| if o.text(g) == s.name { Some(&d) } else { dropped.get(o.text(g)) }).is_some_and(|d| d.get(k as usize).is_some_and(|&x| x)) { todo.push(x) }
                            let (g, k) = h[f as usize];
                            todo.push(f);
                        _ => {}
                        AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => todo.push(e),
                        AN::App(f, x) | AN::Named(f, _, _, x) => {
                        AN::Global(g, _) => r.extend(id(o.text(g))),
                        AN::Unfold(k, _) if k < INLINE => r.extend(self.unfolds[k as usize].iter().filter_map(|x| id(x))),
                        AN::Var(v) => if code(v) && used.insert(v) { todo.extend(vs.iter().filter(|b| b.0 == v).map(|b| b.1)) },
                        if m < 2 || vars.len() < xs.len() { e.1 = NONE }
                        let (mut h, mut xs) = (a, vec![]);
                        let AN::Global(g, l) = o.n(h) else { todo.push((h, at(1))); todo.extend(xs.iter().map(|&x| (x, if proof && m < 2 { 0 } else { at(2) }))); continue };
                        let e = found.entry(a).or_insert((t, xs.len() as u32, o.text(l).into(), k));
                        let Some(t) = id(o.text(g)) else { continue };
                        let vars: Set<A> = xs.iter().copied().filter(|&x| matches!(o.n(x), AN::Var(_))).collect();
                        n => { o.parts(n, |x| todo.push(x)); }
                        todo.extend(xs.iter().map(|&x| (x, if proof && !proves(o.text(g)) { 0 } else { at(2) })));
                        while let AN::App(f, x) | AN::Named(f, _, _, x) = o.n(h) { xs.push(x); h = f }
                        }
                    AN::Ann(t, e) => todo.extend([(t, 0), (e, at(2))]),
                    AN::Ann(t, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => todo.extend([(t, 0), (e, m)]),
                    AN::App(..) | AN::Named(..) | AN::Global(..) => {
                    AN::Coe(_, l) => todo.extend([(o.lists[l as usize][2], 0), (o.lists[l as usize][3], at(2))]),
                    AN::Elim(x, ms, cs) => { todo.push((x, at(1))); todo.extend(o.lists[ms as usize].iter().map(|&x| (x, 0))); todo.extend(o.lists[cs as usize].iter().map(|&x| (x, at(2)))) }
                    AN::Lam(_, b) | AN::Unfold(_, b) | AN::Case(_, _, b) => todo.push((b, at(2))),
                    AN::Let(_, t, e, b) => todo.extend([(t, 0), (e, at(if matches!(o.n(t), AN::Global(g, _) if o.text(g) == "_") { 1 } else { 2 })), (b, m)]),
                    AN::Pi(..) | AN::Sigma(..) => { o.parts(o.n(a), |x| todo.push((x, 0))); }
                    AN::Record(_, xs) | AN::Tuple(xs) => todo.extend(o.lists[xs as usize].iter().map(|&x| (x, at(2)))),
                    AN::Unfold(STATED | INLINE, e) => todo.push((e, m)),
                    if std::mem::replace(&mut stamp[a as usize], at) == at { continue }
                    if std::mem::replace(&mut stamp[a as usize], at) == at { continue }
                    match o.n(a) {
                    match o.n(a) {
                    n => { o.parts(n, |x| todo.push((x, at(1)))); }
                    o.parts(o.n(a), |x| todo.push(x));
                    }
                    }
                    }
                (s.binders.iter().map(|b| (b.var, b.ty)).collect(), terms(&mut s.clone()).into_iter().skip(s.binders.len()).map(|x| *x).collect())
                (s.result, s.body) = (t, Body::Term(b));
                AN::Ann(t, e) => AN::Ann(go!(t), go!(e)),
                AN::App(g, x) => AN::App(go!(g), go!(x)),
                AN::Case(c, s, b) => AN::Case(go!(c), sym!(s), go!(b)),
                AN::Coe(v, xs) => AN::Coe(var(f, to, v), all!(xs)),
                AN::Dim(d) => AN::Dim(d),
                AN::Elim(x, ms, cs) => AN::Elim(go!(x), all!(ms), all!(cs)),
                AN::Global(g, l) => AN::Global(sym!(g), to.sym(&levels(f, o.text(l)))),
                AN::Lam(v, b) => AN::Lam(var(f, to, v), go!(b)),
                AN::Let(v, t, e, b) => AN::Let(var(f, to, v), go!(t), go!(e), go!(b)),
                AN::Named(g, m, s, x) => AN::Named(go!(g), m, sym!(s), go!(x)),
                AN::Nat(n) => { let r = to.nat(o.nats[n as usize].clone()); f.done.insert(a, r); return r }
                AN::Pi(v, t, b) => AN::Pi(var(f, to, v), go!(t), go!(b)),
                AN::Proj(x, l) => AN::Proj(go!(x), sym!(l)),
                AN::Record(l, xs) => { let l: Vec<u32> = o.lists[l as usize].iter().map(|&s| sym!(s)).collect(); AN::Record(to.list(&l), all!(xs)) }
                AN::Sigma(v, t, b) => AN::Sigma(var(f, to, v), go!(t), go!(b)),
                AN::TLam(v, t, b) => AN::TLam(var(f, to, v), go!(t), go!(b)),
                AN::Tuple(xs) => AN::Tuple(all!(xs)),
                AN::Unfold(k, x) => AN::Unfold(k, go!(x)),
                AN::Univ(l) => AN::Univ(to.sym(&levels(f, o.text(l)))),
                AN::Var(v) => AN::Var(var(f, to, v)),
                at += 1;
                at += 1;
                continue;
                d = e;
                f.done.insert(a, r);
                for (k, &(v, a)) in vs.iter().enumerate().rev() { if !d.get(k).is_some_and(|&x| x) { t = o.push(AN::Pi(v, a, t)); b = o.push(AN::Lam(v, b)) } }
                if !seen.insert((a, m)) { continue }
                if e == d || !matches!(s.body, Body::Data { .. }) { d = e; break }
                if let AN::Unfold(k, _) = o.n(s.result) { t = o.push(AN::Unfold(k, t)) }
                let (mut g, Body::Term(b)) = (From { o: &u.o, vars, levels, done: Map::default() }, &s.body) else { unreachable!() };
                let (mut todo, mut r) = (roots.to_vec(), more.iter().filter_map(|x| id(x)).collect::<Vec<u32>>());
                let (mut todo, mut used, mut seen): (_, Set<V>, Map<u32, Option<&Vec<bool>>>) = (roots.clone(), Set::default(), Map::default());
                let (s, AN::Global(_, l)) = (&u.slots[k], o.n(h)) else { unreachable!() };
                let (t, mut b) = (go(&mut g, to, s.result, moved), go(&mut g, to, *b, moved));
                let (vs, mut t, mut b) = inner(o, s);
                let at = |x: u8| if m == 0 { 0 } else { x };
                let e: Vec<bool> = vs.iter().map(|v| code(v.0) && !used.contains(&v.0)).collect();
                let levels = s.levels.iter().map(|x| &**x).zip(levels(f, o.text(l)).split(", ").map(String::from)).collect();
                let n = rest[i..].find([' ', ',', ')']).map_or(rest.len(), |n| i + n);
                let r = if to.inferable(b) { b } else { to.optional(t, b) };
                let vars = s.binders.iter().zip(xs.iter().rev()).map(|(b, &x)| { let AN::Var(v) = o.n(x) else { unreachable!() }; (b.var, var(f, to, v)) }).collect();
                loop { match to.n(b) { AN::Unfold(STATED | INLINE, e) => b = e, AN::Ann(_, e) if matches!(to.n(e), AN::Unfold(STATED, _)) => b = e, _ => break } }
                match o.n(a) {
                r
                r.push_str(&rest[..i]); r.push_str(f.levels.get(&rest[i..n]).map_or(&rest[i..n], |x| x));
                rest = &rest[n..];
                return r;
                while let Some(a) = todo.pop() {
                while let Some(a) = todo.pop() {
                }
                }
                }
            // A type names itself in its constructors, so its dropped codes are found by iteration.
            // The place of a term. 0: in a type, or in data within a proof; 1: antt infers its type; 2: antt checks it against a type.
            [(&all[..n], &[][..]), (&all[n..], &s.unfolding[..])].map(|(roots, more)| {
            f.done.insert(a, r);
            for b in &mut s.binders { b.var = var(&mut f, &mut to, b.var) }
            for x in terms(s) { *x = go(&mut f, &mut to, *x, moved) }
            if !live(k) { continue }
            if !vs.iter().any(|v| code(v.0)) { continue }
            if d.contains(&true) { dropped.insert(s.name.clone(), d); }
            if is_inner(s) {
            if keep || s.mutual != 0 || matches!(s.body, Body::Hole) { continue }
            if let Body::Data { params, .. } = &mut s.body { *params -= d.iter().filter(|&&x| x).count() }
            if let Body::Record(fs) = &mut s.body { for x in fs { x.1 = var(&mut f, &mut to, x.1) } }
            if let Some(&r) = f.done.get(&a) { return r }
            if let Some((u, k)) = if let AN::Global(g, _) = o.n(h) { moved(o.text(g)) } else { None } {
            let (mut h, mut xs) = (a, vec![]);
            let (mut r, mut rest) = (String::new(), l);
            let (mut seen, mut found): (Set<(A, u8)>, Map<A, (u32, u32, String, usize)>) = Default::default();
            let (open, proof) = (matches!(s.kind, "def" | "thm") && matches!(s.body, Body::Term(_)), s.kind == "thm");
            let (vs, mut roots): (Vec<(V, A)>, Vec<A>) = if is_inner(s) { let (vs, t, b) = inner(o, s); (vs, vec![t, b]) } else {
            let all: Vec<A> = terms(&mut s.clone()).into_iter().map(|x| *x).collect();
            let all: Vec<A> = terms(&mut s.clone()).into_iter().map(|x| *x).collect();
            let code = |v: V| o.vars[v as usize].depth % 2 == 1;
            let mut d: Vec<bool> = vs.iter().map(|v| code(v.0)).collect();
            let mut k = 0;
            let mut todo: Vec<(A, u8)> = all.iter().enumerate().map(|(i, &a)| (a, if open && i + 1 == all.len() { 2 } else { 0 })).collect();
            let n = match o.n(a) {
            let n = s.binders.len() + 1;
            let o = f.o;
            let r = to.mk(n);
            let Some(d) = dropped.get(&s.name) else { continue };
            loop {
            macro_rules! all { ($l:expr) => {{ let xs: Vec<A> = o.lists[$l as usize].iter().map(|&x| go!(x)).collect(); to.list(&xs) }} }
            macro_rules! go { ($x:expr) => { go(f, to, $x, moved) } }
            macro_rules! sym { ($s:expr) => { to.sym(o.text($s)) } }
            r
            r + rest
            r.extend(found.into_values());
            r.extend(s.unfolding.iter().filter_map(|x| id(x)).map(|t| (t, NONE, String::new(), k)));
            roots.extend(vs.iter().filter(|v| !code(v.0)).map(|v| v.1));
            s.binders.retain(|_| { k += 1; !d[k - 1] });
            while let AN::App(g, x) | AN::Named(g, _, _, x) = o.n(h) { xs.push(x); h = g }
            while let Some((a, m)) = todo.pop() {
            while let Some(i) = rest.find('ℓ') {
            }
            }
            }
            }
            }
            })
            };
            };
        /// The text of levels, with other names for the parameters.
        _ => false,
        AN::App(f, _) | AN::Named(f, ..) if h[f as usize].0 != NONE => { let (g, k) = h[f as usize]; seen.entry(g).or_insert_with(|| dropped.get(o.text(g))).is_some_and(|d| d.get(k as usize).is_some_and(|&x| x)) }
        AN::Unfold(STATED | INLINE, e) => r[e as usize], AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => r[e as usize], _ => (NONE, 0) }) }
        fn go<'a>(f: &mut From<'a>, to: &mut Out, a: A, moved: &dyn Fn(&str) -> Option<(&'a Unit, usize)>) -> A {
        fn levels(f: &From, l: &str) -> String {
        fn var(f: &mut From, to: &mut Out, v: V) -> V { if v == 0 { return to.blank() } *f.vars.entry(v).or_insert_with(|| to.new_var(f.o.text(f.o.vars[v as usize].hint), f.o.vars[v as usize].depth)) }
        for (k, s) in self.slots.iter().enumerate() {
        for s in &mut self.slots {
        for s in &mut slots {
        for s in &self.slots {
        let (Body::Term(b), true) = (&s.body, s.kind == "thm" && s.unfolding.is_empty()) else { return None };
        let (mut stamp, mut at) = (vec![0u32; o.nodes.len()], 0);
        let (mut stamp, mut at) = (vec![0u32; o.nodes.len()], 0);
        let (mut to, mut slots, mut f) = (Out::default(), self.slots.clone(), From { o: &self.o, vars: Map::default(), levels: Map::default(), done: Map::default() });
        let (o, mut r) = (&self.o, vec![]);
        let gone = gone(o, dropped);
        let h = heads(o);
        let mut roots: Vec<&mut A> = self.slots.iter_mut().flat_map(terms).collect();
        let o = &mut self.o;
        let o = &self.o;
        let o = &self.o;
        let s = &self.slots[k];
        o.keep(&mut roots, &gone);
        r
        self.slots.iter().map(|s| {
        Some(self.o.dag_size(&[*b]))
        struct From<'a> { o: &'a Out, vars: Map<V, V>, levels: Map<&'a str, String>, done: Map<A, A> }
        to.blank();
        to.steps = self.o.steps;
        Unit { o: to, slots, unfolds: self.unfolds.clone() }
        }
        }
        }
        }
        }
        }
        }).collect()
    (r, t, b)
    /// Adds the codes that the slots don't use to `dropped`, which must already have all that they name. keep: nothing is added.
    /// Each call in the live slots, once: the name, the number of arguments if the body may replace the call (else NONE), the levels and the calling slot.
    /// For each slot, the names in its signature and in its body.
    /// Keeps only the terms that the slots reach, without the dropped binders and arguments.
    /// proves tells whether a name is that of a theorem.
    /// The size of the slot's body, if it is a lemma that may stand in place of its call.
    /// The slots with the bodies that `moved` gives in place of their calls.
    for &n in &o.nodes { r.push(match n { AN::App(f, _) | AN::Named(f, ..) => { let h = r[f as usize]; (h.0, h.1 + 1) } AN::Global(g, _) => (g, 0),
    if let AN::Unfold(_, u) = o.n(t) { t = u }
    let (mut t, mut r) = (s.result, vec![]);
    let Body::Term(mut b) = s.body else { unreachable!() };
    let h = heads(o);
    let mut r: Vec<&mut A> = s.binders.iter_mut().map(|b| &mut b.ty).collect();
    let mut r: Vec<(u32, u32)> = Vec::with_capacity(o.nodes.len());
    let mut seen: Map<u32, Option<&Vec<bool>>> = Map::default();
    match &mut s.body { Body::Term(b) => r.push(b), Body::Record(f) => r.extend(f.iter_mut().map(|x| &mut x.2)), Body::Data { ctors, .. } => r.extend(ctors.iter_mut().map(|x| &mut x.1)), Body::Hole => {} }
    o.nodes.iter().map(|&n| match n {
    pub fn analyze(&self, dropped: &mut Dropped, keep: bool) {
    pub fn calls(&self, live: &dyn Fn(usize) -> bool, id: &dyn Fn(&str) -> Option<u32>, proves: &dyn Fn(&str) -> bool) -> Vec<(u32, u32, String, usize)> {
    pub fn movable(&self, k: usize) -> Option<usize> {
    pub fn names(&self, id: &dyn Fn(&str) -> Option<u32>) -> Vec<[Vec<u32>; 2]> {
    pub fn rebuild(&mut self, dropped: &Dropped) {
    pub fn size(&self, k: usize) -> usize { if let Body::Term(b) = self.slots[k].body { self.o.dag_size(&[b]) } else { 0 } }
    pub fn with_bodies<'a>(&'a self, moved: &dyn Fn(&str) -> Option<(&'a Unit, usize)>) -> Unit {
    r
    r
    r.push(&mut s.result);
    while let (AN::Pi(v, a, u), AN::Lam(w, c)) = (o.n(t), o.n(b)) { if v != w { break } r.push((v, a)); (t, b) = (u, c) }
    }
    }
    }
    }
    }
    }
    }).collect()
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! After all is translated: drops the codes that a declaration takes and doesn't use, from its signature and from all its uses,
//! and puts an auxiliary proof in the place of its one call.
/// For a name: which of its arguments are dropped.
/// For each node: the global at its head, as a symbol, and its number of arguments.
/// Marks the applications whose argument is dropped.
/// The slots of one item, with their terms.
/// The terms of a slot: those of its signature, and those of its body.
/// The variables of a lemma that has its binders in its type, each with its type, and what follows them in the type and the body.
fn heads(o: &Out) -> Vec<(u32, u32)> {
fn inner(o: &Out, s: &Slot) -> (Vec<(V, A)>, A, A) {
fn is_inner(s: &Slot) -> bool { s.kind == "aux" && s.binders.is_empty() && matches!(s.body, Body::Term(_)) }
fn terms(s: &mut Slot) -> Vec<&mut A> {
impl Unit {
pub fn gone(o: &Out, dropped: &Dropped) -> Vec<bool> {
pub struct Unit { pub o: Out, pub slots: Vec<Slot>, pub unfolds: Vec<Vec<String>> }
pub type Dropped = Map<String, Vec<bool>>;
use crate::out::*;
use crate::util::*;
}
}
}
}
}
