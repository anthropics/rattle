



                        else if !self.l.o.inferable(a) { written = m }
                        else if let Some(u) = u { out.insert(a, u); want(&mut uses, &mut heap, u, 1.0) }
                        if (m - 1.0) * self.down_to(a, &shared, 1e4) * GAIN < size { out.insert(a, NONE); shared.remove(&a); written = m }
                        let (u, size) = self.best_type(a, scope, &shared, &out, &mut seen);
                        tried.insert(a);
                    (s.result, s.body) = (marked[n], Body::Term(marked[n + 1]));
                    crate::print::untyped_both(&self.l.o, &s, marked[n + 1], &opts)
                    for (x, &t) in s.binders.iter_mut().zip(&marked) { x.ty = t }
                    if !out.contains_key(&a) && !matches!(self.l.o.n(a), AN::Ann(..)) {
                    if self.line(&items).iter().all(|x| scope.line.contains(x)) { found = Some((u, size)) }
                    let (mut s, n) = (s.clone(), marked.len() - 2);
                    let d = self.cx.inst(d, &xs);
                    let items = self.items_of(t);
                    let N::Pi(d, b) = self.cx.n(t) else { unreachable!() };
                    let t = self.cx.take(m);
                    let x = self.fresh(t, d, if let PK::Proof(s) = p.kind { proof_tag(s) } else { DATA }, &xs);
                    self.cx.push(t);
                    t = b;
                    written = 1.0;
                    xs.push(x);
                    } else if out.get(&a) == Some(&NONE) { written = m }
                *b = self.state_types(*b, &Scope { line: s.unfolding.clone(), levels: &levels, vars: &vars, body: true });
                AN::App(f, x) => AN::App(head(o, f, types, done), go(o, x, types, done).1),
                AN::Named(f, m, l, x) => AN::Named(if let AN::App(..) | AN::Named(..) = o.n(f) { go(o, f, types, done).0 } else { go(o, f, types, done).1 }, m, l, go(o, x, types, done).1),
                for p in &sig.params[from..] {
                if m >= 2.0 && (a < old || self.l.o.nodes.len() < 4 * old as usize + 100_000) && self.l.types.0.contains_key(&a) {
                if self.l.types.0.contains_key(&a) && tried.insert(a) { let u = uses.entry(a).or_default(); u.0 = u.0.max(3.0); if !u.2 { u.2 = true; heap.push(a) } }
                if size < MOST && self.may_name(u, shared, scope.levels) && self.within(u, a, scope.vars) && !self.may_reach(u, a, out, seen) && !self.names_replaced(u, a, checked) && (!checked || self.serves_all(h, &hs)) {
                if written > had { self.l.o.parts(self.l.o.n(a), |x| want(&mut uses, &mut heap, x, written - had)); }
                least = least.min(size);
                let (m, had, _) = uses[&a];
                let (mut todo, mut seen) = (vec![t], Set::default());
                let (sig, mut t, mut xs) = self.l.types.2[k as usize].clone();
                let from = xs.len();
                let mut written = m;
                let r = if let Res::Proof(s) = sig.res { self.form_ty(s, r) } else { self.ty(r) };
                let r = self.cx.inst(t, &xs);
                let size = self.down_to(u, shared, 10.0 * MOST);
                n => o.map(n, &mut |o, x| go(o, x, types, done).1),
                n @ (AN::Raw(..) | AN::Elim(..) | AN::Case(..) | AN::Site(..) | AN::Mark(..) | AN::Inst(..) | AN::Unfold(..)) => o.map(n, &mut |o, x| go(o, x, types, done).0),
                None => b,
                None => crate::print::untyped(&self.l.o, marked[0], &opts, scope.vars, scope.body),
                return (None, seen.len() as f64 * 1.3);
                self.l.in_proof = proof;
                Some(&NONE) => o.mk(AN::Unfold(INLINE, b)),
                Some(&t) => { let (t, e) = (go(o, t, types, done).1, o.mk(AN::Unfold(STATED, b))); o.mk(AN::Ann(t, e)) }
                Some(s) => {
                uses.insert(a, (uses[&a].0, written.max(had), false));
                while let Some(e) = todo.pop() { if seen.insert(e) { self.cx.n(e).map(|x, _| { todo.push(x); x }); } }
                xs[from..].iter().rev().fold(r, |r, &x| { let (v, a) = (self.v(x, false), self.local_ty(x, false)); self.l.o.mk(AN::Pi(Mode::Explicit, v, a, r)) })
                }
                }
                }
                }
            (b, c)
            (Has::Form(s, p), Has::Form(r, q)) => s == r && self.same_form(s, p, q),
            (Has::Type(a), Has::Type(b)) | (Has::Code(a), Has::Code(b)) => self.soft(a, b),
            (s.body, s.result) = (Body::Term(rs.pop().unwrap()), rs.pop().unwrap());
            (self.l.in_proof, self.cx.k.mode, self.l.used) = (was.0, was.1, used);
            *n += 1;
            // The printer binds more than was counted, where a term stands under several binders of one variable.
            _ => false,
            deep();
            done.insert(a, (b, c));
            for (x, t) in s.binders.iter_mut().zip(rs) { x.ty = t }
            for a in bare.into_iter().map(|b| back.get(&b).copied().unwrap_or(b)) {
            for b in &mut s.binders { b.ty = self.state_types(b.ty, &Scope { line: vec![], levels: &levels, vars: &vars, body: false }) }
            for x in std::mem::take(&mut self.l.used) { if !used.contains(&x) { self.l.types.1.insert(crate::base::item_name(x.0, x.1), x); } }
            Has::After(k) => {
            Has::Code(t) => { let (l, a) = (self.alev(t), self.ty(t)); self.l.o.call("Coded", &l, &[a]) }
            Has::Form(s, p) => { if !self.has_shape(s, p) { crate::fail!("internal", "no such form") } self.form_ty(s, p) }
            Has::Rest(_) => unreachable!(),
            Has::Type(t) => self.ty(t),
            Has::TypeOf(e) => { let t = self.cx.infer(e); self.ty(t) }
            Has::Universe(t) => { let l = self.alev(t); self.l.o.univ(&l) }
            if !u.2 && u.1 < 2.0 { u.2 = true; heap.push(x) }
            if *n == 1 || !self.l.types.0.contains_key(&a) { self.l.o.parts(self.l.o.n(a), |x| todo.push(x)); }
            if *n == 2 { continue }
            if heap.is_empty() { return rs.copy_from_slice(&marked) }
            if let (AN::Global(g, _), Some(known)) = (o.n(x), &*known) { if self.l.types.1.get(o.text(g)).is_some_and(|i| !known.contains(&i.0) && !crate::base::is_base(i.0)) { return false } }
            if let AN::Global(_, l) | AN::Univ(l) = o.n(x) { if o.text(l).split([' ', ',', '(', ')']).any(|w| w.starts_with('ℓ') && !levels.iter().any(|l| l == w)) { return false } }
            if let Body::Term(b) = &mut s.body {
            if let Has::Rest(t) = h {
            if let Has::Universe(_) = h { return (None, 0.0) }
            if let Ok(u) = u {
            if let Some(&r) = done.get(&a) { return r }
            if let Some((u, size)) = found { return (Some(u), size) }
            if matches!(o.n(x), AN::Global(g, _) if self.l.types.6.contains(o.text(g))) { return false }
            if n >= most { break }
            if round == ROUNDS || rs.iter().all(|&r| self.l.o.tree(r) < 300) { return rs.copy_from_slice(&marked) }
            if shared.contains(&x) || !seen.insert(x) { continue }
            if shared.contains(&x) || matches!(o.n(x), AN::Var(_)) || o.tree(x) > 8 && !seen.insert(x) { continue }
            if std::mem::replace(&mut seen[x as usize], *walk) == *walk { continue }
            if x == a || steps > 20_000 { return true }
            let (m, was, used) = (self.cx.mark(), (self.l.in_proof, self.cx.k.mode), std::mem::take(&mut self.l.used));
            let (u, mut found) = (attempt(|| self.written(h)), None);
            let b = o.mk(n);
            let back: Map<A, A> = done.iter().map(|(&a, b)| (b.0, a)).collect();
            let bare = attempt(|| match slot {
            let c = match types.get(&a) {
            let line = match self.l.o.n(s.result) { AN::Unfold(k, _) if k < INLINE => self.l.split.unfolds[k as usize].clone(), _ => vec![] };
            let marked: Vec<A> = rs.iter().map(|&r| { let m = go(&mut self.l.o, r, &out, &mut done); if slot.is_some() { m.1 } else { m.0 } }).collect();
            let mut done = Map::default();
            let mut rs: Vec<A> = s.binders.iter().map(|b| b.ty).chain([s.result, *b]).collect();
            let n = count.entry(a).or_default();
            let n = match o.n(a) {
            let Ok(bare) = bare else { return rs.copy_from_slice(&marked) };
            let opts = crate::print::Opts::new(&unfolds);
            let u = uses.entry(x).or_default();
            let unfolds = |k: u32| self.l.split.unfolds[k as usize].clone();
            n += 1.0;
            o.parts(o.n(x), |y| todo.push(y));
            o.parts(o.n(x), |y| todo.push(y));
            o.parts(o.n(x), |y| todo.push(y));
            s.result = self.state_types(s.result, &Scope { line, levels: &levels, vars: &vars, body: false });
            self.cx.drop_to(m);
            self.l.in_proof = s.kind == "aux";
            self.l.in_proof = true;
            self.state_all(&mut rs, &Scope { line: vec![], levels: &levels, vars: &[], body: true }, Some(&s));
            steps += 1;
            todo.extend(stated.get(&x).filter(|&&t| t != NONE));
            u.0 += n;
            while let Some(a) = heap.pop() {
            }
            }
            }
            }
            }
            }
            });
            };
            };
        (None, if least < 1e9 { least * 5.0 } else { 0.0 })
        (self.cx.k.limit, self.cx.k.mode, self.cx.k.eager) = before;
        (self.l.in_proof, self.l.sites.frozen, self.cx.k.steps) = (was.0, was.1, was.3);
        (self.l.sites.frozen, self.cx.k.mode) = (false, mode);
        (self.l.sites.frozen, self.cx.k.steps) = (true, 0);
        (self.l.sites.frozen, self.l.in_proof, self.cx.k.steps) = (true, false, 0);
        *walk += 1;
        // Parents come before their parts. For each term: how often it is wanted, how often written, and whether it is in the heap.
        // The parts that occur more than once. A term that no let can bind is written each time, so its parts count each time too.
        // What antt writes is larger than the stated type, and much larger where it may unfold.
        /// a with its parts marked, without and with its own mark.
        all.unwrap_or(false)
        false
        fn go(o: &mut Out, a: A, types: &Map<A, A>, done: &mut Map<A, (A, A)>) -> (A, A) {
        fn head(o: &mut Out, f: A, types: &Map<A, A>, done: &mut Map<A, (A, A)>) -> A { let r = go(o, f, types, done); if matches!(o.n(f), AN::App(..)) { r.0 } else { r.1 } }
        fn want(uses: &mut Map<A, (f64, f64, bool)>, heap: &mut std::collections::BinaryHeap<A>, x: A, n: f64) {
        for &(h, t, _) in &hs {
        for &r in rs.iter() { want(&mut uses, &mut heap, r, 1.0) }
        for _ in 0..k { let N::Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        for _ in k..n { let AN::App(g, _) = self.l.o.n(f) else { return }; f = g }
        for round in 0.. {
        hs.sort_by_key(|h| std::cmp::Reverse(h.2));
        if !on() || self.open.is_none() || s.mutual != 0 || !matches!(s.body, Body::Term(_) | Body::Hole) { return s }
        if !on() || self.open.is_none() || self.l.dec.on || self.l.rec.on || matches!(self.l.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole) { return }
        if checked && hs.len() == 8 { return (None, 0.0) }
        if k >= n || sig.params.iter().any(|p| p.plain) || sig.params[k..].iter().any(|p| matches!(p.kind, PK::Type { .. })) { return }
        if k.limit == 0 || k.limit > end { k.limit = end }
        if let (Body::Term(b), true) = (&s.body, proof && crate::table::on() && s.unfolding.is_empty() && !matches!(self.l.o.n(s.result), AN::Unfold(..))) {
        if let AN::Var(v) | AN::Inst(v, _) = n { r.push(v) }
        if let Some(r) = self.l.types.4.get(&a) { return r.clone() }
        if shared.contains(&u) && matches!(self.l.types.0[&u][0].0, Has::Universe(_)) { 1.0 } else { n }
        let (before, end) = ((k.limit, k.mode, k.eager), k.steps + SEARCH);
        let (checked, mut least) = (!self.l.o.inferable(a) || self.constructed(a), 1e9f64);
        let (h, t) = *self.l.types.3.get(&a)?;
        let (levels, vars) = (s.levels.clone(), s.binders.iter().map(|b| b.var).collect::<Vec<V>>());
        let (m, mode) = (self.cx.mark(), self.cx.k.mode);
        let (mut count, mut todo): (Map<A, u8>, _) = (Map::default(), rs.to_vec());
        let (mut s, proof) = (s.clone(), matches!(s.kind, "thm" | "aux"));
        let (mut todo, mut steps) = (vec![u], 0);
        let (mut uses, mut heap, mut seen): (Map<A, (f64, f64, bool)>, std::collections::BinaryHeap<A>, (Vec<u32>, u32)) = Default::default();
        let (n, mut kids) = (self.l.o.n(a), vec![]);
        let (o, mut todo, mut n, mut seen) = (&self.l.o, vec![], 1.0, Set::default());
        let (o, mut todo, mut seen, known) = (&self.l.o, vec![u], Set::default(), KNOWN.read().unwrap());
        let (x, y) = (self.free(u), self.free(a));
        let all = attempt(|| hs.iter().all(|&(g, ..)| g == h || match (typed(self, h), typed(self, g)) {
        let depth = |v: &V| self.l.o.vars[*v as usize].depth;
        let Has::Rest(_) = x.0 else { return };
        let items = self.items_of(t);
        let k = &mut self.cx.k;
        let mut hs = self.l.types.0[&a].clone();
        let mut out = Map::default();
        let mut r: Vec<V> = sets.iter().enumerate().flat_map(|(k, s)| s.iter().copied().filter(move |&x| !under(k) || Some(x) != v)).collect();
        let mut shared: Set<A> = count.into_iter().filter(|&(a, n)| n == 2 && self.l.types.0.contains_key(&a)).map(|x| x.0).collect();
        let mut tried = Set::default();
        let n = xs.len().min(sig.params.len());
        let o = &self.l.o;
        let o = &self.l.o;
        let o = &self.l.o;
        let old = self.l.o.nodes.len() as A;
        let own = o.variables(&[a]);
        let r = sets.into_iter().find(|s| **s == r[..]).unwrap_or_else(|| r.into());
        let sets: Vec<Rc<[V]>> = kids.iter().map(|&x| self.free(x)).collect();
        let Some([x]) = self.l.types.0.get_mut(&f).map(|v| &mut v[..]) else { return };
        let Some(k) = (0..sig.params.len()).rposition(|i| sig.params[i].mode != Mode::Explicit || sig.takes[i]).map(|k| k + 1) else { return };
        let t = self.cx.take(m);
        let top = y.iter().map(depth).max().unwrap_or(0);
        let typed = |tr: &mut Tr, x: Has| if let Has::TypeOf(e) = x { Has::Type(tr.cx.infer(e)) } else { x };
        let u = attempt(|| self.written(h));
        let under = |k: usize| match n { AN::Lam(..) => true, AN::Pi(..) | AN::Sigma(..) | AN::TLam(..) => k == 1, AN::Let(..) => k + 1 == kids.len(), AN::Coe(..) => k == 2, _ => false };
        let v = self.l.o.parts(n, |x| if x != NONE { kids.push(x) });
        let v = self.l.types.0.entry(a).or_default();
        let was = (self.l.in_proof, self.l.sites.frozen, self.cx.mark(), self.cx.k.steps);
        match h {
        match v.iter_mut().find(|x| x.0 == h) { Some(x) => x.2 += n, None => if v.len() < 8 { v.push((h, t, n)) } }
        matches!(o.n(a), AN::Global(g, l) if o.text(l).is_empty() && crate::names::is_ctor(o.text(g)))
        o.parts(o.n(u), |y| todo.push(y));
        o.variables(&[u]).into_iter().any(|v| !own.contains(&v) && o.replaced.contains(&v) && (checked || o.is_free(v, u)))
        r
        r.sort(); r.dedup();
        s
        seen.resize(o.nodes.len(), 0);
        self.cx.drop_to(was.2);
        self.cx.push(t);
        self.l.types.2.push((sig.clone(), t, xs[..k].to_vec()));
        self.l.types.4.insert(a, r.clone());
        self.l.types.6.remove(&s.name);
        true
        u.ok().filter(|&u| self.l.o.tree(u) < 2000 && !self.constructed(a) && self.free(u).is_empty() && self.line(&items).is_empty())
        while let AN::App(f, _) | AN::Named(f, ..) = o.n(a) { a = f }
        while let Some(a) = todo.pop() {
        while let Some(x) = todo.pop() {
        while let Some(x) = todo.pop() {
        while let Some(x) = todo.pop() {
        x.0 = Has::After(self.l.types.2.len() as u32);
        x.iter().all(|v| y.contains(v) || outer.contains(v) || depth(v) < top)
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
        } else {
        }));
    /** a constant's signature, what is left of its type, and its first arguments */ Vec<(Arc<Sig>, E, Vec<E>)>,
    /** the item's lemmas, and those of them that don't stand before the slot in hand */ pub Set<String>, Set<String>);
    /** the type that follows from the term alone, with the term's whole trace */ Map<A, (Has, T)>, /** the free variables */ Map<A, Rc<[V]>>,
    /// a proves p in the shape s, if nothing else is known of it.
    /// antt can't infer the type of the term. Does h describe its type at each use, as a short search shows? The traces are pushed.
    /// Are the variables of u bound where a let of a stands? outer: those that are bound around all lets.
    /// Are u's levels in scope, and its names declared?
    /// As has, for a type that follows from the term alone. t is the trace of the whole term.
    /// Before the slots of an item are marked, in their order.
    /// Do the parts of u, and their stated types, lead to a? True also if the walk is long.
    /// f is the main part of a constant of the type t at xs. Notes the type of the call at its arguments up to the last named one.
    /// Gives b the types of a, if it has none.
    /// If antt can infer the type of a, this matters only where the variable is free in u.
    /// Notes the parts of items that the stated types have brought into a text with these names.
    /// The number of u's nodes down to shared parts, or `most` if that is less.
    /// The same for the binders' types, the result and the proof of a slot, which share their lets.
    /// The slot with its shared parts marked.
    /// The term r with each shared part marked: with the type to state, or to be written at each use.
    /// The type of the closed term a, if it is small and closed, and neither needs a shut definition unfolded.
    /// The type that a let of a states, and the size of the type that the kernel gets.
    /// u names a variable that a doesn't, and for which a term was put in. Where a stands, that name may mean another variable.
    fn best_type(&mut self, a: A, scope: &Scope, shared: &Set<A>, out: &Map<A, A>, seen: &mut (Vec<u32>, u32)) -> (Option<A>, f64) {
    fn constructed(&self, mut a: A) -> bool {
    fn down_to(&self, u: A, shared: &Set<A>, most: f64) -> f64 {
    fn may_name(&self, u: A, shared: &Set<A>, levels: &[String]) -> bool {
    fn may_reach(&self, u: A, a: A, stated: &Map<A, A>, (seen, walk): &mut (Vec<u32>, u32)) -> bool {
    fn names_replaced(&self, u: A, a: A, checked: bool) -> bool {
    fn serves_all(&mut self, h: Has, hs: &[(Has, T, u32)]) -> bool {
    fn state_all(&mut self, rs: &mut [A], scope: &Scope, slot: Option<&Slot>) {
    fn state_types(&mut self, r: A, scope: &Scope) -> A { let mut rs = [r]; self.state_all(&mut rs, scope, None); rs[0] }
    fn within(&mut self, u: A, a: A, outer: &[V]) -> bool {
    fn written(&mut self, h: Has) -> A {
    pub fn begin_types(&mut self) { self.l.types.6 = self.l.types.5.clone() }
    pub fn free(&mut self, a: A) -> Rc<[V]> {
    pub fn has(&mut self, a: A, h: Has, t: T, n: u32) {
    pub fn has_as(&mut self, a: A, b: A) { if a != b { if let Some(v) = self.l.types.0.get(&a).cloned() { self.l.types.0.entry(b).or_insert(v); } } }
    pub fn has_else(&mut self, a: A, s: Sh, p: E) { if !self.l.types.0.contains_key(&a) { self.has(a, Has::Form(s, p), 0, 0) } }
    pub fn has_own(&mut self, a: A, h: Has, t: T) { self.has(a, h, t, 0); if self.l.types.0.contains_key(&a) { self.l.types.3.entry(a).or_insert((h, t)); } }
    pub fn has_rest(&mut self, mut f: A, mut t: E, sig: &Arc<Sig>, xs: &[E]) {
    pub fn own_type(&mut self, a: A) -> Option<A> {
    pub fn types_use<'a>(&mut self, names: impl Iterator<Item = &'a String>) { self.l.used.extend(names.filter_map(|n| self.l.types.1.get(n))) }
    pub fn with_types(&mut self, s: &Slot) -> Slot {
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
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! So a shared term states the type at which it is most often used, and that type shares its parts with the text.
//! The types that the lets of an exact text state. antt would write out the type that it infers, with little shared, and compare it anew at each use.
/// A let is left out if its type has more nodes than this many times those that it saves.
/// A type with this many unshared nodes isn't stated.
/// For each term, the types at which it was checked, each with its trace and the number of such checks.
/// How often the printer is asked for the lets that have no type yet.
/// In a text that is exact throughout (TR_EXACT).
/// The items that have a text. A stated type names no other.
/// The most steps that serves_all may take.
/// The names that may unfold where the text stands, and the levels in scope.
/// The type of a translated term, by a term of Lean's: this type, this term's type, Coded of this type, the proposition in this shape, or this type's universe (which no let states).
const GAIN: f64 = 2.0;
const MOST: f64 = 3000.0;
const ROUNDS: u32 = 3;
const SEARCH: u64 = 250_000;
impl Tr {
pub enum Has { Type(E), TypeOf(E), Code(E), Form(Sh, E), Universe(E), /** the rest of the type of a constant that is partly applied, which no let states */ Rest(E), /** the same, which a let states: an index into Types::calls */ After(u32) }
pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| !crate::table::held() && std::env::var_os("TR_EXACT").is_some()); *ON }
pub static KNOWN: std::sync::RwLock<Option<Set<ItemId>>> = std::sync::RwLock::new(None);
pub struct Types(Map<A, Vec<(Has, T, u32)>>, /** the parts of items that types have named */ Map<String, (ItemId, &'static str)>,
struct Scope<'a> { line: Vec<String>, levels: &'a [String], vars: &'a [V], body: bool }
use crate::kernel::T;
use crate::level::ItemId;
use crate::out::*;
use crate::sig::*;
use crate::term::*;
use crate::tr::*;
use crate::util::*;
use std::rc::Rc;
use std::sync::Arc;
}
