// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The last step: writes out.rs's slots as AnTT text, and each as a line of JSON for the drafts.
//! In a large term, a part that would print several times is bound by a let where that saves text, right under the binder of its innermost variable.
use crate::out::*;
use crate::util::*;
use std::fmt::Write;
use std::rc::Rc;

pub struct Opts<'a> {
    /// The names for Unfold(k, e). With none, e prints alone.
    unfold: &'a dyn Fn(u32) -> Vec<String>,
}
impl<'a> Opts<'a> {
    pub fn new(unfold: &'a dyn Fn(u32) -> Vec<String>) -> Self { Opts { unfold } }
}
/// A body, or a part of a signature, of at most so many characters is printed with nothing shared.
const BODY_TREE: u32 = 300;
const SIG_TREE: u32 = 3000;
/// The least size of a shared term, and of one whose let must state its type.
const SHARE: u32 = 12;
const SHARE_TYPED: u32 = 60;
/// What a let costs, in characters.
const COST: f64 = 14.0;
/// A text longer than this is a failure.
const LIMIT: f64 = 3e8;
#[derive(Default)]
pub struct Emitted {
    name: String, lean: String, kind: &'static str,
    /// A definition's clause is in body, and a theorem's in term.
    pub sig: String, body: String, pub term: String,
    /// The globals that sig and body mention, and those that term mentions: sorted, and without the slot's own names.
    uses: Vec<String>, term_uses: Vec<String>,
    /// All names that a data type or a mutual block declares.
    names: Vec<String>,
}

/// antt infers the term's type.
const INFER: u8 = 1;
/// antt infers the term's type, or a let can state it.
const TYPED: u8 = 2;
/// The term has a _ or the slot's own name in it, so it prints where it stands.
const PINNED: u8 = 4;
/// fv is the set of free variables, and size an estimate of the characters with nothing shared.
#[derive(Clone, Copy)]
struct Info { fv: u32, size: u32, flags: u8 }
/// A number with this bit set isn't a key. Its other bits are the node of a term without parts.
const ATOM: u32 = 1 << 31;
/// A node at one place: under `home`, the key of the binder where a let for it would stand. Key 0 is the root, above the term that is printed.
#[derive(Clone, Copy)]
struct Key {
    node: A, home: u32,
    /// Its parts are kids[kids..kids + n].
    kids: u32, n: u32,
    /// How often the text mentions it, and how often it is written out.
    wanted: f64, written: f64,
    may_bind: bool, bound: bool,
    /// An optional type must be written.
    typed: bool,
    /// The key of the type that its let states, or 0.
    states: u32,
}
type Prec = u16;
const TOP: Prec = 0; const ARROW: Prec = 1; const TIMES: Prec = 14; const APP: Prec = 9000; const ARG: Prec = 9001;
/// A line breaks at the first gap after so many bytes.
const WIDTH: usize = 110;

struct Printer<'a> {
    o: &'a Out, opts: &'a Opts<'a>,
    info: Map<A, Info>,
    /// A set of variables is an index into cells: a shared list, the greatest variable first. 0 is the empty set.
    cells: Vec<(V, u32)>, celltab: Map<(V, u32), u32>, unions: Map<(u32, u32), u32>,
    unfolds: Map<u32, Rc<Vec<String>>>,
    /// The globals in the slot's terms, and those that its Unfolds name. No binder may hide them.
    globals: Set<&'a str>, unfolded: Set<String>,
    /// The keys of the term that is printed. post has them with parts first, and lets has the bound ones by their homes.
    keys: Vec<Key>, kids: Vec<u32>, post: Vec<u32>, memo: Map<(A, u32), u32>, lets: Map<u32, Vec<u32>>, letname: Map<u32, Rc<str>>,
    /// The level and the key of each variable's binder, and of the innermost Unfold, out of which no let moves.
    env: Map<V, (u32, u32)>, level: u32, wall: (u32, u32),
    /// An entry of homes holds only in the scope whose stamp it has.
    stamp: u32, stamps: u32, homes: Vec<(u32, u32, u32)>,
    share: bool,
    /// The names in scope: of each variable, how often each is taken, how many come from each stem, and the stem for each hint.
    name: Map<V, Rc<str>>, live: Map<Rc<str>, u32>, count: Map<Rc<str>, u32>, stems: Map<Sym, Rc<str>>, trail: Vec<(Rc<str>, Rc<str>)>,
    uses: Set<String>,
    /// The data types being declared, which are written without levels in their own declaration.
    inside: Set<&'a str>,
    /// The text, and where its last line starts.
    s: String, line: usize,
    indent: usize, own: &'a str,
    /// hidden: the variables that are bound again in their own scope. leaned: the variables of the types stated for terms whose type antt can't infer.
    hidden: Set<V>, leaned: Vec<u32>,
}

impl<'a> Printer<'a> {
    fn new(o: &'a Out, opts: &'a Opts<'a>) -> Self {
        Printer { o, opts, info: Map::default(), cells: vec![(0, 0)], celltab: Map::default(), unions: Map::default(), unfolds: Map::default(), globals: Set::default(), unfolded: Set::default(),
            keys: vec![], kids: vec![], post: vec![], memo: Map::default(), lets: Map::default(), letname: Map::default(),
            env: Map::default(), level: 0, wall: (0, 0), stamp: 0, stamps: 0, homes: vec![], share: false,
            name: Map::default(), live: Map::default(), count: Map::default(), stems: Map::default(), trail: vec![], uses: Set::default(), inside: Set::default(), s: String::new(), line: 0, indent: 4, own: "", hidden: Set::default(), leaned: vec![] }
    }
    fn list(&self, l: List) -> &'a [u32] { &self.o.lists[l as usize] }
    fn text(&self, s: Sym) -> &'a str { self.o.text(s) }

    fn cell(&mut self, v: V, rest: u32) -> u32 {
        let n = self.cells.len() as u32;
        let c = *self.celltab.entry((v, rest)).or_insert(n);
        if c == n { self.cells.push((v, rest)) }
        c
    }
    fn union(&mut self, a: u32, b: u32) -> u32 {
        if a == b || b == 0 { return a }
        if a == 0 { return b }
        let key = (a.min(b), a.max(b));
        if let Some(&r) = self.unions.get(&key) { return r }
        let ((v, x), (w, y)) = (self.cells[a as usize], self.cells[b as usize]);
        let r = if v == w { let r = self.union(x, y); self.cell(v, r) } else if v > w { let r = self.union(x, b); self.cell(v, r) } else { let r = self.union(a, y); self.cell(w, r) };
        self.unions.insert(key, r);
        r
    }
    fn has(&self, mut s: u32, v: V) -> bool {
        while s != 0 { let (w, r) = self.cells[s as usize]; if w <= v { return w == v } s = r }
        false
    }
    fn remove(&mut self, s: u32, v: V) -> u32 {
        if !self.has(s, v) { return s }
        let (w, r) = self.cells[s as usize];
        if w == v { return r }
        let r = self.remove(r, v);
        self.cell(w, r)
    }
    fn typed(&self, t: A) -> bool { !matches!(self.o.n(t), AN::Global(g, _) if self.text(g) == "_") }
    fn unfold_names(&mut self, k: u32) -> Rc<Vec<String>> {
        if let Some(r) = self.unfolds.get(&k) { return r.clone() }
        let r = Rc::new(if k == OPTIONAL { vec![] } else { (self.opts.unfold)(k) });
        for x in r.iter() { self.unfolded.insert(x.clone()); }
        self.unfolds.insert(k, r.clone());
        r
    }
    fn marked(&self, a: A) -> Option<(A, A)> {
        match self.o.n(a) { AN::Unfold(INLINE, e) => Some((NONE, e)), AN::Ann(t, e) => if let AN::Unfold(STATED, e) = self.o.n(e) { Some((t, e)) } else { None }, _ => None }
    }
    fn info(&mut self, a: A) -> Info {
        if let Some(&i) = self.info.get(&a) { return i }
        if let Some((t, e)) = self.marked(a) {
            let i = self.info(e);
            if t != NONE { self.info(t); }
            self.info.insert(a, i);
            return i;
        }
        let (mut fv, mut size, mut pin) = (0u32, 0u32, 0u8);
        macro_rules! kid { ($x:expr, $more:expr) => {{ let i = self.info($x); fv = self.union(fv, i.fv); size = size.saturating_add(i.size).saturating_add($more); pin |= i.flags & PINNED; i.flags }}; }
        macro_rules! under { ($v:expr, $x:expr, $more:expr) => {{ let i = self.info($x); let f = self.remove(i.fv, $v); fv = self.union(fv, f); size = size.saturating_add(i.size).saturating_add($more); pin |= i.flags & PINNED; i.flags }}; }
        let both = INFER | TYPED;
        let flags = match self.o.n(a) {
            AN::Var(v) => { fv = self.cell(v, 0); size = 2; both }
            AN::Global(g, l) => {
                let (g, l) = (self.text(g), self.text(l));
                self.globals.insert(g);
                size = (g.len() + if l.is_empty() { 0 } else { l.len() + 3 }) as u32;
                if g == "_" || g == self.own { pin = PINNED }
                if g == "_" || l.is_empty() && crate::names::is_ctor(g) { 0 } else { both }
            }
            AN::App(f, x) => { let i = kid!(f, 2); kid!(x, 0); if i & INFER != 0 { both } else { 0 } }
            AN::Named(f, _, l, x) => { let i = kid!(f, 6 + self.text(l).len() as u32); kid!(x, 0); if i & INFER != 0 { both } else { 0 } }
            AN::Lam(v, b) => { under!(v, b, 6); 0 }
            AN::TLam(v, t, b) => { kid!(t, 8); under!(v, b, 2) & both }
            AN::Pi(v, t, b) | AN::Sigma(v, t, b) => { let i = kid!(t, 8); let j = under!(v, b, 0); if i & j & INFER != 0 { both } else { 0 } }
            AN::Let(v, t, e, b) => { if self.typed(t) { kid!(t, 3); } kid!(e, 12); under!(v, b, 0) & both }
            AN::Ann(t, e) if self.o.is_optional(a) => { let i = self.info(t); (fv, pin) = (i.fv, i.flags & PINNED); kid!(e, 0); TYPED }
            AN::Ann(t, e) => { kid!(t, 16); kid!(e, 0); both }
            AN::Proj(x, l) => { kid!(x, 2 + self.text(l).len() as u32); both }
            AN::Record(ls, xs) => { for (&l, &x) in self.list(ls).iter().zip(self.list(xs)) { kid!(x, 5 + self.text(l).len() as u32); } size = size.saturating_add(10); 0 }
            AN::Tuple(xs) => { for &x in self.list(xs) { kid!(x, 2); } 0 }
            AN::Univ(l) => { size = 5 + self.text(l).len() as u32; both }
            AN::Nat(_) | AN::Dim(_) => { size = 2; 0 }
            AN::Coe(v, l) => { let l = self.list(l); kid!(l[0], 10); kid!(l[1], 0); under!(v, l[2], 0); kid!(l[3], 0); both }
            AN::Unfold(k, e) => { let i = kid!(e, 0); if self.unfold_names(k).is_empty() { i & !PINNED } else { size = size.saturating_add(20); 0 } }
            AN::Elim(x, ms, cs) => { kid!(x, 16); for &m in self.list(ms) { kid!(m, 2); } for &c in self.list(cs) { kid!(c, 3); } both }
            AN::Case(c, _, b) => { let i = self.info(c); size = i.size; kid!(b, 2); 0 }
        };
        let i = Info { fv, size, flags: flags | pin };
        self.info.insert(a, i);
        i
    }

    /// The level and the key of the innermost binder of a variable in the set s.
    fn home(&mut self, s: u32) -> (u32, u32) {
        if s == 0 { return (0, 0) }
        let h = self.homes[s as usize];
        if h.0 == self.stamp { return (h.1, h.2) }
        let (v, rest) = self.cells[s as usize];
        let e = self.env.get(&v).copied().unwrap_or((0, 0));
        let r = if e.0 == self.level { e } else { let r = self.home(rest); if r.0 > e.0 { r } else { e } };
        self.homes[s as usize] = (self.stamp, r.0, r.1);
        r
    }
    /// Are the variables of the set s bound at this level or above?
    fn in_scope(&self, mut s: u32, level: u32) -> bool {
        while s != 0 {
            let (v, rest) = self.cells[s as usize];
            if !self.env.get(&v).map_or(self.name.contains_key(&v), |e| e.0 <= level) { return false }
            s = rest;
        }
        true
    }
    fn meets(&self, mut s: u32, vs: &Set<V>) -> bool {
        while s != 0 { let (v, rest) = self.cells[s as usize]; if vs.contains(&v) { return true } s = rest }
        false
    }
    fn atom(&self, a: A) -> bool { matches!(self.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_)) }
    fn under<T>(&mut self, v: V, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
        self.level += 1; self.stamps += 1;
        // A variable that its scope doesn't name gets no name, so no stated type may name it.
        let named = match self.keys[k as usize].node { NONE => true, a => match self.o.n(a) {
            AN::Lam(_, b) | AN::Pi(_, _, b) | AN::Sigma(_, _, b) | AN::TLam(_, _, b) => self.uses_var(b, v),
            AN::Coe(_, l) => self.uses_var(self.list(l)[2], v),
            _ => true,
        } };
        let (old, stamp) = (self.env.insert(v, (if named { self.level } else { u32::MAX }, k)), self.stamp);
        if old.is_some() || self.name.contains_key(&v) { self.hidden.insert(v); }
        self.stamp = self.stamps;
        let r = f(self);
        match old { Some(e) => { self.env.insert(v, e); } None => { self.env.remove(&v); } }
        self.level -= 1; self.stamp = stamp;
        r
    }
    fn walled<T>(&mut self, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
        self.level += 1;
        let old = std::mem::replace(&mut self.wall, (self.level, k));
        let r = f(self);
        self.wall = old; self.level -= 1;
        r
    }
    fn new_key(&mut self, node: A, home: u32, may_bind: bool) -> u32 {
        if self.keys.len() > 200_000_000 { crate::fail!("too-large", "the term has too many parts to print") }
        self.keys.push(Key { node, home, kids: 0, n: 0, wanted: 0.0, written: 0.0, may_bind, bound: false, typed: false, states: 0 });
        self.keys.len() as u32 - 1
    }
    fn close(&mut self, k: u32, kids: &[u32]) -> u32 {
        let key = &mut self.keys[k as usize];
        key.kids = self.kids.len() as u32; key.n = kids.len() as u32;
        self.kids.extend_from_slice(kids);
        self.post.push(k);
        k
    }
    /// May a let bind f, the head of an application?
    fn may_bind_head(&self, f: A) -> bool {
        let f = self.marked(f).map_or(f, |m| m.1);
        let mut h = f;
        if matches!(self.o.n(f), AN::App(..)) { return false }
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.o.n(h) { if matches!(self.o.n(self.marked(x).map_or(x, |m| m.1)), AN::Lam(..) | AN::TLam(..)) { return false } h = g }
        !matches!(self.o.n(h), AN::Global(g, _) if self.text(g) == "◌≡◌")
    }
    /// The key of a, here. inline: it must print in place. lams: so many λs at its head belong to a case's pattern.
    fn visit(&mut self, a: A, inline: bool, lams: usize) -> u32 {
        let (mark, a) = self.marked(a).map_or((None, a), |(t, e)| (Some(t), e));
        let n = self.o.n(a);
        if let AN::Unfold(k, e) = n { if self.unfolds[&k].is_empty() { return self.visit(e, inline, lams) } }
        if self.atom(a) { return a | ATOM }
        let i = self.info[&a];
        let (mut home, mut states, mut never) = (0, None, false);
        if self.share {
            states = mark;
            if states == Some(NONE) { (states, never) = (None, true) }
            let h = self.home(i.fv);
            home = if h.0 > self.wall.0 { h.1 } else { self.wall.1 };
            if !inline {
                if let Some(&k) = self.memo.get(&(a, home)) { return k }
                states = states.filter(|t| self.info[t].flags & PINNED == 0 && self.in_scope(self.info[t].fv, h.0.max(self.wall.0)));
                // If antt can't infer the term's type, the stated type must mean the same at each use, so none of its variables may be bound again.
                if let (Some(t), 0) = (states, i.flags & TYPED) { let fv = self.info[&t].fv; if self.meets(fv, &self.hidden) { states = None } else { self.leaned.push(fv) } }
            }
        }
        let may_bind = self.share && !inline && !never && (i.flags & TYPED != 0 || states.is_some()) && i.flags & PINNED == 0 && i.size >= if i.flags & INFER != 0 { SHARE } else { SHARE_TYPED };
        let k = self.new_key(a, home, may_bind);
        if self.share && !inline { self.memo.insert((a, home), k); }
        if let (Some(t), true) = (states, may_bind) { self.keys[k as usize].states = self.visit(t, false, 0) }
        match n {
            AN::App(f, x) => { let f = self.visit(f, !self.may_bind_head(f), 0); let x = self.visit(x, false, 0); self.close(k, &[f, x]) }
            AN::Named(..) => {
                let (mut h, mut xs) = (a, vec![]);
                while let AN::App(f, x) | AN::Named(f, _, _, x) = self.o.n(h) { xs.push(x); h = f }
                let mut ks = vec![self.visit(h, true, 0)];
                for &x in xs.iter().rev() { ks.push(self.visit(x, false, 0)) }
                self.close(k, &ks)
            }
            AN::Lam(v, b) => {
                let b = self.under(v, k, |p| p.visit(b, lams > 1, lams.saturating_sub(1)));
                self.close(k, &[b])
            }
            AN::Pi(v, t, b) | AN::Sigma(v, t, b) | AN::TLam(v, t, b) => { let t = self.visit(t, false, 0); let b = self.under(v, k, |p| p.visit(b, false, 0)); self.close(k, &[t, b]) }
            AN::Let(v, t, e, b) => {
                let t = if self.typed(t) { Some(self.visit(t, false, 0)) } else { None };
                let e = self.visit(e, false, 0);
                let b = self.under(v, k, |p| p.visit(b, false, 0));
                match t { Some(t) => self.close(k, &[e, b, t]), None => self.close(k, &[e, b]) }
            }
            AN::Ann(t, e) => { let t = self.visit(t, false, 0); let e = self.visit(e, false, 0); self.close(k, &[t, e]) }
            AN::Proj(x, _) => { let x = self.visit(x, false, 0); self.close(k, &[x]) }
            AN::Record(_, xs) | AN::Tuple(xs) => { let ks: Vec<u32> = self.list(xs).iter().map(|&x| self.visit(x, false, 0)).collect(); self.close(k, &ks) }
            AN::Coe(v, l) => {
                let l = self.list(l);
                let (r, s) = (self.visit(l[0], false, 0), self.visit(l[1], false, 0));
                let t = self.under(v, k, |p| p.visit(l[2], false, 0));
                let x = self.visit(l[3], false, 0);
                self.close(k, &[r, s, t, x])
            }
            AN::Unfold(_, e) => { let e = self.walled(k, |p| p.visit(e, false, 0)); self.close(k, &[e]) }
            AN::Elim(x, ms, cs) => {
                let mut ks = vec![self.visit(x, false, 0)];
                for &m in self.list(ms) { ks.push(self.visit(m, false, 0)) }
                for &c in self.list(cs) { ks.push(self.visit(c, true, 0)) }
                self.close(k, &ks)
            }
            AN::Case(_, sh, b) => { let n = self.text(sh).len(); let b = self.visit(b, n > 0, n); self.close(k, &[b]) }
            _ => unreachable!(),
        }
    }
    fn kids_of(&self, k: u32) -> std::ops::Range<usize> { let k = &self.keys[k as usize]; k.kids as usize..(k.kids + k.n) as usize }
    fn kid(&self, k: u32, i: usize) -> u32 { self.kids[self.keys[k as usize].kids as usize + i] }
    /// Decides what is bound, parents before children.
    fn decide(&mut self) {
        let mut total = 0.0;
        self.keys[0].wanted = 1.0;
        for j in (0..self.post.len()).rev() {
            let k = self.post[j];
            let key = self.keys[k as usize];
            let mut written = key.wanted;
            let (mut bound, mut typed) = (false, key.typed);
            if key.may_bind && key.wanted > 0.0 {
                let h = self.keys[key.home as usize].written;
                let (m, size) = (key.wanted / h, self.info[&key.node].size as f64);
                if m > 1.5 && (m - 1.0) * size > COST + 4.0 * m { bound = true; typed = true; written = h }
            }
            let kk = &mut self.keys[k as usize];
            kk.written = written; kk.bound = bound; kk.typed = typed;
            total += written * (4 + 4 * key.n) as f64;
            if bound && key.states != 0 && key.states & ATOM == 0 { self.keys[key.states as usize].wanted += written }
            let n = if k == 0 || key.node == NONE { None } else { Some(self.o.n(key.node)) };
            for (i, x) in self.kids_of(k).enumerate() {
                let x = self.kids[x];
                if x & ATOM != 0 { continue }
                match n {
                    Some(AN::Ann(..)) if i == 0 && !typed && self.o.is_optional(key.node) => continue,
                    Some(AN::Let(..)) if i == 1 && typed => self.keys[x as usize].typed = true,
                    Some(AN::Proj(..) | AN::Elim(..)) if i == 0 => self.keys[x as usize].typed = true,
                    _ => {}
                }
                self.keys[x as usize].wanted += written;
            }
        }
        if total > LIMIT { crate::fail!("too-large", "the text would have about {total:.0} characters") }
        for &k in &self.post { let key = &self.keys[k as usize]; if key.bound { self.lets.entry(key.home).or_default().push(k) } }
    }

    fn free(&self, s: &str) -> bool { !self.live.contains_key(s) && !self.globals.contains(s) && !self.unfolded.contains(s) }
    fn take(&mut self, stem: Rc<str>, s: Rc<str>) -> Rc<str> {
        *self.live.entry(s.clone()).or_insert(0) += 1;
        *self.count.entry(stem.clone()).or_insert(0) += 1;
        self.trail.push((stem, s.clone()));
        s
    }
    fn fresh(&mut self, stem: Rc<str>, numbered: bool) -> Rc<str> {
        if !numbered && self.free(&stem) { return self.take(stem.clone(), stem) }
        let mut n = self.count.get(&stem).copied().unwrap_or(0) + numbered as u32;
        let sep = if stem.ends_with(|c: char| c.is_ascii_digit()) { "_" } else { "" };
        loop {
            let s = format!("{stem}{sep}{}", n.max(1));
            if self.free(&s) && !crate::names::is_global(&s) { return self.take(stem, s.into()) }
            n += 1;
        }
    }
    fn fresh_var(&mut self, v: V) -> Rc<str> {
        let h = self.o.vars[v as usize].hint;
        let stem = match self.stems.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::names().param(self.text(h)).into(); self.stems.insert(h, b.clone()); b } };
        self.fresh(stem, false)
    }
    fn release(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (b, s) = self.trail.pop().unwrap();
            *self.count.get_mut(&b).unwrap() -= 1;
            let c = self.live.get_mut(&s).unwrap(); *c -= 1;
            if *c == 0 { self.live.remove(&s); }
        }
    }
    fn set(&mut self, v: V, s: Rc<str>) -> (V, Option<Rc<str>>) { (v, self.name.insert(v, s)) }
    fn unset(&mut self, old: Vec<(V, Option<Rc<str>>)>) { for (v, s) in old.into_iter().rev() { match s { Some(s) => { self.name.insert(v, s); } None => { self.name.remove(&v); } } } }
    /// The name of a signature's binder. Named arguments mention it, so it can't change.
    fn fixed(&mut self, s: &str) -> Rc<str> {
        if self.globals.contains(s) || self.unfolded.contains(s) { crate::fail!("name-clash", "the binder {s} hides a global") }
        let s: Rc<str> = s.into();
        self.take(s.clone(), s)
    }

    fn put(&mut self, s: &str) { self.s.push_str(s) }
    fn newline(&mut self) { while self.s.ends_with(' ') { self.s.pop(); } self.s.push('\n'); self.line = self.s.len(); for _ in 0..self.indent { self.s.push(' ') } }
    fn gap(&mut self) { if self.s.len() - self.line > WIDTH { self.newline() } else { self.s.push(' ') } }
    fn paren(&mut self, on: bool, f: impl FnOnce(&mut Self)) { if on { self.s.push('(') } f(self); if on { self.s.push(')') } }
    fn global(&mut self, g: Sym) { let g = self.text(g); let n = if g.starts_with("ℤ.") { "ℤ" } else { g }; if !self.uses.contains(n) { self.uses.insert(n.into()); } self.put(g) }
    fn node(&self, k: u32) -> AN { if k & ATOM != 0 { self.o.n(k & !ATOM) } else { self.o.n(self.keys[k as usize].node) } }
    fn bound(&self, k: u32) -> bool { k & ATOM == 0 && self.keys[k as usize].bound }
    fn in_place(&self, k: u32) -> bool { k & ATOM == 0 && !self.keys[k as usize].bound }
    fn has_lets(&self, k: u32) -> bool { self.lets.contains_key(&k) }
    fn uses_var(&self, b: A, v: V) -> bool { self.has(self.info[&b].fv, v) }

    /// Prints a, sharing its parts if it is larger than `tree`.
    fn root(&mut self, a: A, prec: Prec, tree: u32) {
        let size = self.info(a).size;
        self.share = size > tree;
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        loop {
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            let k = self.new_key(a, 0, false);
            let x = self.visit(a, false, 0);
            self.close(k, &[x]);
            if !self.leaned.iter().any(|&s| self.meets(s, &self.hidden)) { break }
        }
        self.decide();
        self.term(0, prec)
    }
    /// A chain of keys. Each has a binder's type and the next key, and the last has the result r and the proof b.
    fn visit_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
        let k = self.new_key(NONE, 0, false);
        let Some((&(v, t), rest)) = bs.split_first() else { let (r, b) = (self.visit(r, false, 0), self.visit(b, false, 0)); return self.close(k, &[r, b]) };
        let t = self.visit(t, false, 0);
        let x = self.under(v, k, |p| p.visit_both(rest, r, b));
        self.close(k, &[t, x])
    }
