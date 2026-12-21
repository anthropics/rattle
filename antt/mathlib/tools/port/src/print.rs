// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AnTT text from out.rs's slots. A subterm that would print more than once under the binder of its innermost variable is bound there by a let.
use crate::out::*;
use crate::util::*;
use std::fmt::Write;
use std::rc::Rc;

pub struct Opts<'a> {
    /// The names for Unfold(k, e); none: e alone.
    pub unfold: &'a dyn Fn(u32) -> Vec<String>,
    /// A body, and a part of a signature, shorter than this as a tree is printed as a tree.
    pub body_tree: u32,
    pub sig_tree: u32,
    /// The least size of a shared term.
    pub share: u32,
    /// What a let costs, in characters.
    pub cost: f64,
    /// A function with its first arguments may be shared.
    pub partial: u32,
    /// A let stands as near to its uses as it can.
    pub sink: bool,
    /// A text longer than this is a failure.
    pub limit: f64,
    /// Operators between their arguments, a last λ without brackets, and only the implicit binders that the body names.
    pub readable: bool,
    /// Types, instances and short data are not shared.
    pub loose: bool,
    /// l, r or n, and the precedence
    pub fixity: fn(&str) -> Option<(char, u16)>,
}
impl<'a> Opts<'a> {
    pub fn new(unfold: &'a dyn Fn(u32) -> Vec<String>) -> Self {
        Opts { unfold, body_tree: 300, sig_tree: 3000, share: 12, cost: 14.0, partial: 3, sink: false, limit: 3e8, readable: false, loose: false, fixity: |_| None }
    }
    pub fn readable(unfold: &'a dyn Fn(u32) -> Vec<String>, fixity: fn(&str) -> Option<(char, u16)>) -> Self {
        Opts { unfold, body_tree: 1500, sig_tree: 3000, share: 40, cost: 60.0, partial: 0, sink: true, limit: 1e7, readable: true, loose: false, fixity }
    }
}
#[derive(Default, Clone, Debug)]
pub struct Emitted {
    pub name: String, pub lean: String, pub kind: String,
    pub sig: String, pub body: String, pub term: String,
    /// What sig and body name, and what term names. Sorted; the slot's own names are left out.
    pub uses: Vec<String>, pub term_uses: Vec<String>,
    /// All that a data, record or mutual slot declares.
    pub names: Vec<String>,
    /// The printer has bound something by a let.
    pub shared: bool,
}

const INFER: u8 = 1; // antt infers its type
const TYPED: u8 = 2; // so it does if the λs at its head have types
const PINNED: u8 = 4; // holds a blank or a hole
const PRETYPE: u8 = 8;
#[derive(Clone, Copy)]
struct Info { fv: u32, size: u32, flags: u8 }
const ATOM: u32 = 1 << 31;
#[derive(Clone, Copy)]
struct Key { node: A, home: u32, kids: u32, n: u32, abs: f64, eff: f64, cand: bool, bound: bool, typed: bool, wall: bool, /** no let can stand around it */ tight: bool, /** what stands above all its uses, and how deep */ up: u32, deep: u32, /** the key of the type that its let states, or 0 */ states: u32 }
// Precedences
type Prec = u16;
const TOP: Prec = 0; const ARROW: Prec = 1; const TIMES: Prec = op(2); const APP: Prec = 9000; const ARG: Prec = 9001;
const fn op(p: u16) -> Prec { 10 + 2 * p }
const WIDTH: usize = 110;

struct P<'a> {
    o: &'a Out, opts: &'a Opts<'a>,
    info: Map<A, Info>,
    cells: Vec<(V, u32)>, celltab: Map<(V, u32), u32>, unions: Map<(u32, u32), u32>,
    unfolds: Map<u32, Rc<Vec<String>>>,
    /// The types of proofs
    globals: Set<&'a str>, more: Set<String>,
    // one root's graph
    keys: Vec<Key>, kids: Vec<u32>, post: Vec<u32>, memo: Map<(A, u32), u32>, lets: Map<u32, Vec<u32>>, letname: Map<u32, Rc<str>>, lettexts: Set<Rc<str>>,
    env: Map<V, (u32, u32)>, level: u32, wall: (u32, u32), stamp: u32, stamps: u32, homes: Vec<(u32, u32, u32)>, share: bool, /** only a tactic's calls at a hypothesis are shared */ calls: bool,
    /// The variables that are bound again in their own scope, and the variables of the types that were given to terms that are checked only.
    again: Set<V>, leaned: Vec<u32>,
    // names in scope
    name: Map<V, Rc<str>>, live: Map<Rc<str>, u32>, count: Map<Rc<str>, u32>, base: Map<Sym, Rc<str>>, trail: Vec<(Rc<str>, Rc<str>)>,
    uses: Set<String>, helpers: Vec<(V, A, A)>,
    /// Globals that a parameter hides, and their paths
    hidden: Map<String, String>, levels: Vec<(String, String)>,
    /// The data types being declared: they take no levels there.
    inside: Set<&'a str>,
    s: String, line: usize, indent: usize, who: &'a str, /** share, cost and partial for this root */ tune: (u32, f64, u32), /** the names that this λ has bound already */ beside: Vec<Rc<str>>, /** nothing follows the term that is opened next */ end: bool, /** how deep in ‖ ‖ and in ∣ ∣ */ bars: [u32; 2],
}

fn tactic(s: &str) -> bool { matches!(s, "_" | "hlevel" | "assumption" | "omega" | "simp" | "rw" | "rw⁻¹" | "grw" | "cc" | "grind" | "grind_qf" | "search" | "reify" | "first_of" | "vin" | "V" | "vproj" | "cap") }

impl<'a> P<'a> {
    fn new(o: &'a Out, opts: &'a Opts<'a>) -> Self {
        P { o, opts, info: Map::default(), cells: vec![(0, 0)], celltab: Map::default(), unions: Map::default(), unfolds: Map::default(), globals: Set::default(), more: Set::default(),
            keys: vec![], kids: vec![], post: vec![], memo: Map::default(), lets: Map::default(), letname: Map::default(), lettexts: Set::default(),
            env: Map::default(), level: 0, wall: (0, 0), stamp: 0, stamps: 0, homes: vec![], share: false, calls: false, again: Set::default(), leaned: vec![],
            name: Map::default(), live: Map::default(), count: Map::default(), base: Map::default(), trail: vec![], uses: Set::default(), helpers: vec![], hidden: Map::default(), levels: o.levels.clone(), inside: Set::default(), s: String::new(), line: 0, indent: 4, who: "", tune: (opts.share, opts.cost, opts.partial), beside: vec![], end: false, bars: [0; 2] }
    }
    fn list(&self, l: List) -> &'a [u32] { &self.o.lists[l as usize] }
    fn text(&self, s: Sym) -> &'a str { self.o.text(s) }

    // Sets of variables: shared lists, the greatest first. 0 is empty.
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
    fn is_dim(&self, a: A) -> bool { matches!(self.o.n(a), AN::Global(g, _) if self.text(g) == "𝕀" || self.text(g) == "𝔽") }
    fn typed(&self, t: A) -> bool { t != NONE && !matches!(self.o.n(t), AN::Global(g, _) if matches!(self.text(g), "_" | "instance")) }
    /// A Let whose type is the word instance
    fn instance(&self, t: A) -> bool { t != NONE && matches!(self.o.n(t), AN::Global(g, _) if self.text(g) == "instance") }
    fn var_ty(&self, v: V) -> Option<A> { let t = self.o.vars[v as usize].ty; if t == NONE || self.is_dim(t) { None } else { Some(t) } }
    fn unfold_names(&mut self, k: u32) -> Rc<Vec<String>> {
        if let Some(r) = self.unfolds.get(&k) { return r.clone() }
        let r = Rc::new(if k == OPT { vec![] } else if k == INT { vec![INT_HANDLE.to_string()] } else { (self.opts.unfold)(k) });
        for x in r.iter() { self.more.insert(x.clone()); }
        self.unfolds.insert(k, r.clone());
        r
    }
    fn marked(&self, a: A) -> Option<(A, A)> {
        match self.o.n(a) { AN::Unfold(INLINE, e) => Some((NONE, e)), AN::Ann(t, e) => if let AN::Unfold(STATED, e) = self.o.n(e) { Some((t, e)) } else { None }, _ => None }
    }
    #[allow(unused_assignments)]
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
                if g == "_" || g == self.who { pin = PINNED }
                if tactic(g) || l.is_empty() && crate::names::is_ctor(g) || crate::dec_arith::by_goal(g) { 0 } else { both }
            }
            AN::App(f, x) => { let i = kid!(f, 2); kid!(x, 0); if i & INFER != 0 { both } else { 0 } }
            AN::Named(f, _, l, x) => { let i = kid!(f, 6 + self.text(l).len() as u32); kid!(x, 0); if i & INFER != 0 && !matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == "sealed") { both } else { 0 } }
            AN::Lam(v, b) => {
                let i = under!(v, b, 6);
                match self.var_ty(v) { Some(t) => if self.info(t).flags & PINNED == 0 { i & TYPED } else { 0 }, None => 0 }
            }
            AN::TLam(v, t, b) => { kid!(t, 8); under!(v, b, 2) & both }
            AN::Mark(_, x) => kid!(x, 0) & !PINNED,
            AN::Inst(v, x) => { let i = kid!(x, 24); let c = self.cell(v, 0); fv = self.union(fv, c); i & !PINNED }
            AN::Site(k, x) => { let i = kid!(x, 0); pin = 0; if self.o.sites[k as usize].1 { 0 } else { i & both } }
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) => { let i = kid!(t, 8); let j = under!(v, b, 0); if (i | j) & PRETYPE != 0 || self.is_dim(t) { PRETYPE } else if i & j & INFER != 0 { both } else { 0 } }
            AN::Let(v, t, e, b) => { if self.typed(t) { kid!(t, 3); } kid!(e, 12); under!(v, b, 0) & (both | PRETYPE) }
            AN::Ann(t, e) if self.o.is_optional(a) => { kid!(t, 0); size = 0; kid!(e, 0); TYPED }
            AN::Ann(t, e) => { kid!(t, 16); kid!(e, 0); both }
            AN::Proj(x, l) => { kid!(x, 2 + self.text(l).len() as u32); both }
            AN::Record(ls, xs) => { for (&l, &x) in self.list(ls).iter().zip(self.list(xs)) { kid!(x, 5 + self.text(l).len() as u32); } size = size.saturating_add(10); 0 }
            AN::Tuple(xs) => { for &x in self.list(xs) { kid!(x, 2); } 0 }
            AN::Univ(l) => { size = 5 + self.text(l).len() as u32; both }
            AN::Nat(_) | AN::Dim(_) => { size = 2; 0 }
            AN::Coe(v, l) => { let l = self.list(l); kid!(l[0], 10); kid!(l[1], 0); under!(v, l[2], 0); kid!(l[3], 0); both }
            AN::Unfold(k, e) => { let i = kid!(e, 0); if self.unfold_names(k).is_empty() { i & !PINNED } else { size = size.saturating_add(20); 0 } }
            AN::Hole => { size = 2; pin = PINNED; 0 }
            AN::Elim(x, ms, cs) => { kid!(x, 16); for &m in self.list(ms) { kid!(m, 2); } for &c in self.list(cs) { kid!(c, 3); } if self.list(ms).is_empty() || matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == crate::wf::FUNCTION) { 0 } else { both } }
            AN::Case(c, _, b) => { let i = self.info(c); size = i.size; kid!(b, 2); 0 }
            AN::Raw(t, xs) => { let t = self.text(t); for &x in self.list(xs) { kid!(x, 1); } if t[1..].starts_with("rw ") || t[1..].starts_with("simp ") || t == "c$:" || t == "i$, " { pin = 0 } if t == "i$," { pin = PINNED } size = size.saturating_add(t.len() as u32); if t.starts_with('i') { both } else { 0 } }
        };
        let i = Info { fv, size, flags: flags | pin };
        self.info.insert(a, i);
        i
    }

    // The graph of one root: a key is a node under one binder of its innermost variable.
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
    fn atom(&self, a: A) -> bool { matches!(self.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole | AN::Site(..)) }
    fn under<T>(&mut self, v: V, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
        self.level += 1; self.stamps += 1;
        // A variable that its scope doesn't name gets no name, so no stated type may name it.
        let named = match self.keys[k as usize].node { NONE => true, a => match self.o.n(a) { AN::Lam(_, b) | AN::Pi(_, _, _, b) | AN::Sigma(_, _, b) | AN::TLam(_, _, b) => self.uses_var(b, v), AN::Coe(_, l) => self.uses_var(self.list(l)[2], v), _ => true } };
        let (old, stamp) = (self.env.insert(v, (if named { self.level } else { u32::MAX }, k)), self.stamp);
        if old.is_some() || self.name.contains_key(&v) { self.again.insert(v); }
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
    fn new_key(&mut self, node: A, home: u32, cand: bool, wall: bool) -> u32 {
        if self.keys.len() > 200_000_000 { crate::fail!("too-large", "the printer's graph") }
        self.keys.push(Key { node, home, kids: 0, n: 0, abs: 0.0, eff: 0.0, cand, bound: false, typed: false, wall, tight: wall, up: u32::MAX, deep: 0, states: 0 });
        self.keys.len() as u32 - 1
    }
    fn close(&mut self, k: u32, kids: &[u32]) -> u32 {
        let key = &mut self.keys[k as usize];
        key.kids = self.kids.len() as u32; key.n = kids.len() as u32;
        self.kids.extend_from_slice(kids);
        self.post.push(k);
        k
    }
    /// A scope of its own for a: nothing in it is bound outside.
    fn visit_wall(&mut self, a: A, lams: usize) -> u32 {
        let k = self.new_key(a, 0, false, true);
        let x = self.walled(k, |p| p.visit(a, lams > 0, lams));
        self.close(k, &[x])
    }
    /// May f, a function with its first arguments, be bound?
    fn partial(&self, f: A) -> bool {
        let f = self.marked(f).map_or(f, |m| m.1);
        let (mut h, mode) = (f, self.tune.2);
        if self.opts.readable {
            let (mut g, mut n) = (f, [0, 0]);
            loop { match self.o.n(g) { AN::App(x, _) => { n[1] += 1; g = x } AN::Named(x, ..) => { n[0] += 1; g = x } AN::Site(_, x) => g = x, _ => break } }
            if matches!(self.o.n(g), AN::Global(x, l) if crate::pretty::open_call(self.text(x), !self.text(l).is_empty(), n[0], n[1])) { return false }
        }
        if mode == 1 || !matches!(self.o.n(f), AN::App(..) | AN::Named(..)) { return true }
        if mode == 0 || mode == 3 && matches!(self.o.n(f), AN::App(..)) { return false }
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.o.n(h) { if matches!(self.o.n(self.marked(x).map_or(x, |m| m.1)), AN::Lam(..) | AN::TLam(..)) { return false } h = g }
        !matches!(self.o.n(h), AN::Global(g, _) if matches!(self.text(g), "◌≡◌" | "◌≡ᵖ◌" | "∀ᵖ" | "∃ᵖ"))
    }
    /// inline: it prints in place. lams: so many λs at its head are a pattern's.
    fn visit(&mut self, a: A, inline: bool, lams: usize) -> u32 {
        let (mark, a) = self.marked(a).map_or((None, a), |(t, e)| (Some(t), e));
        let n = self.o.n(a);
        if let AN::Unfold(k, e) = n { if self.unfolds[&k].is_empty() { return self.visit(e, inline, lams) } }
        if self.atom(a) { return a | ATOM }
        let i = self.info[&a];
        let (mut home, mut states) = (0, None);
        if self.share {
            let h = self.home(i.fv);
            home = if h.0 > self.wall.0 { h.1 } else { self.wall.1 };
            if !inline {
                if let Some(&k) = self.memo.get(&(a, home)) { return k }
                states = mark.filter(|&t| t != NONE && self.info[&t].flags & PINNED == 0 && self.in_scope(self.info[&t].fv, h.0.max(self.wall.0)));
                // A term that is checked only has its type at each place only if the type's variables mean the same there.
                if let (Some(t), 0) = (states, i.flags & INFER) { let fv = self.info[&t].fv; if self.meets(fv, &self.again) { states = None } else { self.leaned.push(fv) } }
            }
        }
        let cand = self.share && !inline && mark != Some(NONE) && (i.flags & TYPED != 0 || states.is_some()) && i.flags & PINNED == 0 && i.size >= if i.flags & INFER != 0 { self.tune.0 } else { 60 }
            && (!self.opts.loose || i.size >= match self.gives(a).0 { 'p' => 40, 'd' => 300, _ => 2000 })
            && (!self.calls || { let mut x = a; while let AN::Mark(_, y) = self.o.n(x) { x = y } matches!(self.o.n(x), AN::Raw(s, _) if self.text(s).ends_with(" at $;")) });
        let k = self.new_key(a, home, cand, false);
        if self.share && !inline { self.memo.insert((a, home), k); }
        if let (Some(t), true) = (states, cand) { self.keys[k as usize].states = self.visit(t, false, 0) }
        self.keys[k as usize].tight = inline || !matches!(n, AN::App(..) | AN::Named(..) | AN::Proj(..) | AN::Tuple(_) | AN::Record(..) | AN::Let(..) | AN::Elim(..) | AN::Coe(..));
        match n {
            AN::App(f, x) => { let at = matches!(self.o.n(x), AN::Var(v) if { let t = self.o.vars[v as usize].ty; t != NONE && self.is_dim(t) }); let f = self.visit(f, !at && !self.partial(f), 0); if f & ATOM == 0 { self.keys[f as usize].tight = true } let x = self.visit(x, false, 0); self.close(k, &[f, x]) }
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
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) | AN::TLam(v, t, b) => { let t = self.visit(t, false, 0); let b = self.under(v, k, |p| p.visit(b, false, 0)); self.close(k, &[t, b]) }
            AN::Let(_, t, e, b) if self.instance(t) => { let e = self.visit(e, true, 0); let b = self.walled(k, |p| p.visit(b, false, 0)); self.close(k, &[e, b]) }
            AN::Let(v, t, e, b) => {
                let t = if self.typed(t) { Some(self.visit(t, false, 0)) } else { None };
                let e = self.visit(e, false, 0);
                let b = self.under(v, k, |p| p.visit(b, false, 0));
                match t { Some(t) => self.close(k, &[e, b, t]), None => self.close(k, &[e, b]) }
            }
            AN::Ann(t, e) => { let t = self.visit(t, false, 0); let e = self.visit(e, false, 0); self.close(k, &[t, e]) }
            AN::Proj(x, _) => { let x = self.visit(x, false, 0); self.close(k, &[x]) }
            AN::Mark(_, x) => { let x = self.visit(x, true, 0); self.close(k, &[x]) }
            AN::Record(_, xs) | AN::Tuple(xs) => { let ks: Vec<u32> = self.list(xs).iter().map(|&x| self.visit(x, false, 0)).collect(); self.close(k, &ks) }
            AN::Coe(v, l) => {
                let l = self.list(l);
                let (r, s) = (self.visit(l[0], false, 0), self.visit(l[1], false, 0));
                let t = self.under(v, k, |p| p.visit(l[2], false, 0));
                let x = self.visit(l[3], false, 0);
                self.close(k, &[r, s, t, x])
            }
            AN::Unfold(_, e) | AN::Inst(_, e) => { let e = self.walled(k, |p| p.visit(e, false, 0)); self.close(k, &[e]) }
            AN::Elim(x, ms, cs) => {
                let mut ks = vec![self.visit(x, false, 0)];
                for &m in self.list(ms) { ks.push(self.visit(m, false, 0)) }
                for &c in self.list(cs) { ks.push(self.visit(c, true, 0)) }
                self.close(k, &ks)
            }
            AN::Case(_, sh, b) => { let n = self.text(sh).len(); let b = self.visit(b, n > 0, n); self.close(k, &[b]) }
            AN::Raw(t, xs) => {
                let (t, xs, mut ks, mut face) = (self.text(t), self.list(xs), vec![], false);
                for (at, c) in t.char_indices() {
                    if c == '↦' { face = true }
                    if c != '$' { continue }
                    let (x, dots) = (xs[ks.len()], t[at + 1..].bytes().take_while(|&b| b == b'.').count());
                    ks.push(if (face || t.starts_with("cunfold ")) && !self.atom(x) { self.visit_wall(x, dots) } else { self.visit(x, dots > 0 || t[at + 1..].starts_with([',', ';', ':']), dots) })
                }
                self.close(k, &ks)
            }
            _ => unreachable!(),
        }
    }
    fn kids_of(&self, k: u32) -> std::ops::Range<usize> { let k = &self.keys[k as usize]; k.kids as usize..(k.kids + k.n) as usize }
    fn kid(&self, k: u32, i: usize) -> u32 { self.kids[self.keys[k as usize].kids as usize + i] }
    /// Decides what is bound, parents before children.
    fn decide(&mut self) {
        let mut total = 0.0;
        self.keys[0].abs = 1.0;
        for j in (0..self.post.len()).rev() {
            let k = self.post[j];
            let key = self.keys[k as usize];
            let mut eff = key.abs;
            let (mut bound, mut typed) = (false, key.typed);
            if key.cand && key.abs > 0.0 {
                let h = self.keys[key.home as usize].eff;
                let (m, size) = (key.abs / h, self.info[&key.node].size as f64);
                if m > 1.5 && (m - 1.0) * size > self.tune.1 + 4.0 * m { bound = true; typed = true; eff = h }
            }
            let mut up = key.up;
            if bound && self.opts.sink {
                while up != key.home && (self.keys[up as usize].tight || self.keys[up as usize].eff > eff * 1.2) { up = self.keys[up as usize].up }
            } else if bound { up = key.home }
            let deep = if up == u32::MAX { 0 } else { self.keys[up as usize].deep + 1 };
            let kk = &mut self.keys[k as usize];
            kk.eff = eff; kk.bound = bound; kk.typed = typed; kk.up = up; kk.deep = deep;
            total += eff * (4 + 4 * key.n) as f64;
            if bound && key.states != 0 && key.states & ATOM == 0 { self.keys[key.states as usize].abs += eff }
            let n = if key.wall { AN::Hole } else { self.o.n(key.node) };
            for (i, x) in self.kids_of(k).enumerate() {
                let x = self.kids[x];
                if x & ATOM != 0 { continue }
                match n {
                    AN::Lam(..) if i == 1 && !typed => continue,
                    AN::Ann(..) if i == 0 && !typed && self.o.is_optional(key.node) => continue,
                    AN::Lam(..) if i == 0 && typed => self.keys[x as usize].typed = true,
                    AN::Let(..) if i == 1 && typed => self.keys[x as usize].typed = true,
                    _ => {}
                }
                self.keys[x as usize].abs += eff;
                if self.opts.sink && eff > 0.0 {
                    let (mut a, mut b) = (self.keys[x as usize].up, k);
                    if a == u32::MAX { a = b }
                    while a != b { if self.keys[a as usize].deep > self.keys[b as usize].deep { a = self.keys[a as usize].up } else { b = self.keys[b as usize].up } }
                    self.keys[x as usize].up = a;
                }
            }
        }
        if total > self.opts.limit { crate::fail!("too-large", "the text has some {total:.0} characters") }
        for &k in &self.post { let key = &self.keys[k as usize]; if key.bound { self.lets.entry(if key.up == key.home { key.home } else { key.up | ATOM }).or_default().push(k) } }
    }

    // Names
    fn free(&self, s: &str) -> bool { !self.live.contains_key(s) && !self.globals.contains(s) && !self.more.contains(s) }
    fn take(&mut self, base: Rc<str>, s: Rc<str>) -> Rc<str> {
        *self.live.entry(s.clone()).or_insert(0) += 1;
        *self.count.entry(base.clone()).or_insert(0) += 1;
        self.trail.push((base, s.clone()));
        s
    }
    fn fresh(&mut self, base: Rc<str>, numbered: bool) -> Rc<str> {
        if !numbered && self.free(&base) { return self.take(base.clone(), base) }
        let mut n = self.count.get(&base).copied().unwrap_or(0) + numbered as u32;
        loop {
            let s = crate::names::again(&base, n.max(1) as usize, numbered);
            if self.free(&s) && !crate::names::is_global(&s) { return self.take(base, s.into()) }
            n += 1;
        }
    }
    fn fresh_var(&mut self, v: V) -> Rc<str> {
        let h = self.o.vars[v as usize].hint;
        let base = match self.base.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::binder(self.text(h)).into(); self.base.insert(h, b.clone()); b } };
        self.fresh(base, false)
    }
    /// A readable binder may hide a variable that its body does not name. beside: the names of its own λ.
    fn fresh_over(&mut self, v: V, b: A, beside: &[Rc<str>]) -> Rc<str> {
        if !self.opts.readable { return self.fresh_var(v) }
        let h = self.o.vars[v as usize].hint;
        let base = match self.base.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::binder(self.text(h)).into(); self.base.insert(h, b.clone()); b } };
        if !self.live.contains_key(&base) || self.globals.contains(&*base) || self.more.contains(&*base) || beside.contains(&base) || self.levels.iter().any(|l| *l.1 == *base) || self.lettexts.contains(&base) { return self.fresh(base, false) }
        let mut s = self.info[&b].fv;
        while s != 0 { let (w, r) = self.cells[s as usize]; if w != v && self.name.get(&w) == Some(&base) { return self.fresh(base, false) } s = r }
        self.take(base.clone(), base)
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
    /// A name that callers write: it stands as it is.
    fn fixed(&mut self, s: &str) -> Rc<str> {
        if self.globals.contains(s) || self.more.contains(s) {
            match crate::names::path(s) { Some(p) if !self.inside.contains(s) => { self.hidden.insert(s.into(), p); } _ => crate::fail!("name-clash", "the binder {s} hides a global") }
        }
        let s: Rc<str> = s.into();
        self.take(s.clone(), s)
    }

    // Text
    fn put(&mut self, s: &str) { self.s.push_str(s) }
    fn newline(&mut self) { while self.s.ends_with(' ') { self.s.pop(); } self.s.push('\n'); self.line = self.s.len(); for _ in 0..self.indent { self.s.push(' ') } }
    fn gap(&mut self) { if self.s.len() - self.line > WIDTH { self.newline() } else { self.s.push(' ') } }
    fn paren(&mut self, on: bool, f: impl FnOnce(&mut Self)) { if on { self.s.push('(') } f(self); if on { self.s.push(')') } }
    fn global(&mut self, g: Sym) { let g = self.text(g); if !self.uses.contains(g) { self.uses.insert(g.into()); } self.put_global(g) }
    fn put_global(&mut self, g: &str) { match self.hidden.get(g) { Some(p) => self.s.push_str(p), None => self.s.push_str(g) } }
    fn put_level(&mut self, l: &str) {
        if self.levels.is_empty() || !l.contains('ℓ') { return self.put(l) }
        for w in l.split_inclusive([' ', ',', '(', ')', '{', '}']) {
            let k = w.trim_end_matches([' ', ',', '(', ')', '{', '}']);
            match self.levels.iter().find(|p| p.0 == k) { Some(p) => { self.s.push_str(&p.1); self.s.push_str(&w[k.len()..]) } None => self.s.push_str(w) }
        }
    }
    fn node(&self, k: u32) -> AN { if k & ATOM != 0 { self.o.n(k & !ATOM) } else { self.o.n(self.keys[k as usize].node) } }
    fn named(&self, k: u32) -> bool { k & ATOM == 0 && self.keys[k as usize].bound }
    fn plain(&self, k: u32) -> bool { k & ATOM == 0 && !self.keys[k as usize].bound && !self.keys[k as usize].wall }
    fn has_lets(&self, k: u32) -> bool { self.lets.contains_key(&k) }
    fn uses_var(&self, b: A, v: V) -> bool { self.has(self.info[&b].fv, v) }

    fn root(&mut self, a: A, prec: Prec, tree: u32) { self.rooted(a, tree, 0); self.term(0, prec) }
    /// lams: so many λs at the head are a pattern's.
    fn rooted(&mut self, a: A, tree: u32, lams: usize) {
        let size = self.info(a).size;
        self.share = size > tree || self.opts.readable;
        self.calls = size <= tree;
        // A text of this length isn't read, so it may as well be short.
        self.tune = if self.opts.readable && size > 12_000 { (12, 14.0, 3) } else { (self.opts.share, self.opts.cost, self.opts.partial) };
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        loop {
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            let k = self.new_key(a, 0, false, true);
            let x = self.visit(a, lams > 0, lams);
            self.close(k, &[x]);
            if !self.leaned.iter().any(|&s| self.meets(s, &self.again)) { break }
        }
        self.decide();
    }
    /// What kind of term a is (see pretty::gives), and a name for it.
    fn gives(&self, mut a: A) -> (char, String) {
        let word = |s: &str| { let w = s.rsplit('-').next().unwrap().trim_end_matches(['\'', 'ᵖ', 'ᶜ']); if w.len() > 1 && w.len() < 16 && w.bytes().all(|b| b.is_ascii_alphabetic() || b == b'_') { crate::names::snake(w) } else { "s".into() } };
        loop {
            match self.o.n(a) {
                AN::App(f, _) | AN::Named(f, ..) | AN::Site(_, f) | AN::Mark(_, f) | AN::Let(_, _, _, f) | AN::TLam(_, _, f) | AN::Lam(_, f) | AN::Inst(_, f) | AN::Unfold(_, f) | AN::Ann(_, f) => a = f,
                AN::Global(g, _) => { let k = crate::pretty::gives(self.text(g)); return (k, if k == 'p' { "h".into() } else { word(self.text(g)) }) }
                AN::Proj(x, l) => { let (k, l) = (self.gives(x).0, self.text(l)); return if k == 'p' { ('p', "h".into()) } else if l.starts_with("to_") || l == "coded" || l == "carrier" { ('t', word(l)) } else { ('d', word(l)) } }
                AN::Var(v) => return if self.text(self.o.vars[v as usize].hint).starts_with('h') { ('p', "h".into()) } else { ('d', "s".into()) },
                AN::Pi(..) | AN::Sigma(..) | AN::Univ(_) => return ('t', "T".into()),
                AN::Raw(..) | AN::Coe(..) => return ('p', "h".into()),
                _ => return ('d', "s".into()),
            }
        }
    }
    /// A chain of keys. Each has a binder's type and the next key, and the last has the result r and the proof b.
    fn visit_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
        let k = self.new_key(NONE, 0, false, true);
        let Some((&(v, t), rest)) = bs.split_first() else { let (r, b) = (self.visit(r, false, 0), self.visit(b, false, 0)); return self.close(k, &[r, b]) };
        let t = self.visit(t, false, 0);
        let x = self.under(v, k, |p| p.visit_both(rest, r, b));
        self.close(k, &[t, x])
    }
    fn decide_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
        (self.share, self.calls, self.tune) = (true, false, (self.opts.share, self.opts.cost, self.opts.partial));
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        let first = loop {
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            let k = self.new_key(NONE, 0, false, true);
            let x = self.visit_both(bs, r, b);
            self.close(k, &[x]);
            if !self.leaned.iter().any(|&s| self.meets(s, &self.again)) { break x }
        };
        self.decide();
        first
    }
    /// Prints a theorem so that its statement and proof begin with the same binders and lets, which antt's kernel then reads and types once.
    fn both(&mut self, s: &Slot, b: A, own: &[String], e: &mut Emitted) {
        let from = s.binders.iter().rposition(|b| b.mode != Mode::Explicit).map_or(0, |k| k + 1);
        let (bs, r, b) = chain_of(self.o, &s.binders[from..], s.result, b);
        let head = Slot { binders: s.binders[..from].to_vec(), ..s.clone() };
        self.sig_head(&head);
        let first = self.decide_both(&bs, r, b);
        let mut chain = vec![first];
        for _ in &bs { chain.push(self.kid(*chain.last().unwrap(), 1)) }
        let (mut stated, mut todo): (Set<u32>, Vec<u32>) = (Set::default(), chain.iter().map(|&k| self.kid(k, 0)).collect());
        while let Some(k) = todo.pop() {
            if k & ATOM != 0 || !stated.insert(k) { continue }
            let key = self.keys[k as usize];
            let skip = (!key.typed && self.o.is_optional(key.node)) as usize;
            todo.extend(self.kids_of(k).skip(skip).map(|i| self.kids[i]));
            if key.bound && key.states != 0 { todo.push(key.states) }
        }
        // The lets that only the proof needs come after all binders.
        let (homes, mut late): (Vec<u32>, Vec<u32>) = ([0].into_iter().chain(chain[..bs.len()].iter().copied()).collect(), vec![]);
        for h in &homes { if let Some(l) = self.lets.get_mut(h) { late.extend(l.iter().filter(|k| !stated.contains(k))); l.retain(|k| stated.contains(k)); if l.is_empty() { self.lets.remove(h); } } }
        let names: Vec<Rc<str>> = bs.iter().map(|x| if x.0 == 0 { "_".into() } else { self.fresh_var(x.0) }).collect();
        for proof in [false, true] {
            let (mark, mut old) = (self.trail.len(), vec![]);
            if proof { self.indent = 2; self.put(&lhs_of(&head)); self.put(" = ") }
            self.put_lets(0);
            for (k, x) in bs.iter().enumerate() {
                if proof { self.put("λ "); self.put(&names[k]); self.put(".") } else { self.put("("); self.put(&names[k]); self.put(" : "); self.term(self.kid(chain[k], 0), TOP); self.put(") →") }
                self.gap();
                old.push(self.set(x.0, names[k].clone()));
                self.put_lets(chain[k]);
            }
            let last = chain[bs.len()];
            if proof && !late.is_empty() { self.lets.insert(last, std::mem::take(&mut late)); self.put_lets(last) }
            self.term(self.kid(last, proof as usize), TOP);
            self.unset(old); self.release(mark);
            if proof { e.term = self.take_text(); e.term_uses = self.take_uses(own) } else { e.sig = self.take_text(); e.uses = self.take_uses(own) }
        }
    }
    /// A theorem's signature up to the end of its binders.
    fn sig_head(&mut self, s: &Slot) {
        let levels: Vec<String> = s.levels.iter().map(|l| self.levels.iter().find(|p| p.0 == *l).map_or(l, |p| &p.1).clone()).collect();
        for l in &levels { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l); }
        self.indent = 4;
        self.put(marks_of(s)); self.put("pub "); self.put(&s.name);
        if !levels.is_empty() { self.put(" {"); self.put(&levels.join(" ")); self.put("}") }
        self.put(" : ");
        if !s.binders.is_empty() { self.binders(&written(s)); self.put(" →"); self.gap() }
    }
    /// The lets of a scope. Their names stay until the caller releases them.
    fn put_lets(&mut self, k: u32) {
        let Some(n) = self.lets.get(&k).map(|l| l.len()) else { return };
        for i in 0..n {
            let l = self.lets[&k][i];
            let base: Rc<str> = if self.opts.readable { self.gives(self.keys[l as usize].node).1.into() } else { "s".into() };
            if self.s.len() - self.line > self.indent && !self.s.ends_with('(') { self.newline() }
            let s = self.fresh(base, true);
            self.put("let "); self.put(&s);
            if let AN::Ann(..) = self.node(l) { self.put(" : "); self.term(self.kid(l, 0), TOP); self.put(" = "); self.term(self.kid(l, 1), TOP) } else {
                let t = self.keys[l as usize].states;
                if t != 0 { self.put(" : "); self.term(t, TOP) }
                self.put(" = "); self.open(l, TOP)
            }
            self.put(" in");
            self.lettexts.insert(s.clone());
            self.letname.insert(l, s);
            if self.s.len() as f64 > 4.0 * self.opts.limit { crate::fail!("too-large", "the text has over {} bytes", self.s.len()) }
        }
        self.newline();
    }
    /// The body of a binder k, behind the lets that stand there.
    fn body(&mut self, k: u32, b: u32, prec: Prec) {
        if !self.has_lets(k) { return self.term(b, prec) }
        let mark = self.trail.len();
        self.paren(prec > TOP, |p| { p.put_lets(k); p.term(b, TOP) });
        self.release(mark)
    }
    fn term(&mut self, k: u32, prec: Prec) {
        if k & ATOM != 0 { return self.put_atom(k & !ATOM, prec) }
        if self.keys[k as usize].bound { let s = self.letname[&k].clone(); return self.put(&s) }
        self.open(k, prec)
    }
    fn put_atom(&mut self, a: A, prec: Prec) {
        match self.o.n(a) {
            AN::Var(v) => { let Some(s) = self.name.get(&v).cloned() else { crate::fail!("unbound", "the variable {} is not bound", self.text(self.o.vars[v as usize].hint)) }; self.put(&s) }
            AN::Global(g, l) => { let l = self.text(l); if l.is_empty() || self.inside.contains(self.text(g)) { self.global(g) } else { self.paren(prec > APP, |p| { p.global(g); p.put(" {"); p.put_level(l); p.put("}") }) } }
            AN::Univ(l) => { let l = self.text(l); self.paren(prec > APP, |p| { p.put("Type "); p.paren(l.contains(' '), |p| p.put_level(l)) }) }
            AN::Nat(n) => { write!(self.s, "{}", self.o.nats[n as usize].to_string()).unwrap() }
            AN::Dim(d) => self.put(if d == 0 { "0" } else { "1" }),
            AN::Hole => self.put("?h"),
            AN::Site(_, x) => {
                let par = prec > APP && matches!(self.o.n(x), AN::Global(_, l) if !self.text(l).is_empty());
                self.paren(par, |p| p.put_atom(x, TOP))
            }
            _ => unreachable!(),
        }
    }
    /// n λs from k on: their names, then the lets and the body. pattern writes the names.
    fn lams(&mut self, k: u32, n: usize, pattern: impl FnOnce(&mut Self, &[Rc<str>])) { self.patterns(k, n, 0, pattern) }
    fn is_split(&self, k: u32) -> bool { self.plain(k) && matches!(self.node(k), AN::Raw(t, _) if self.text(t)[1..].starts_with("split ")) }
    /// let (a, b) = h in body
    fn split(&mut self, k: u32, prec: Prec) {
        let (h, f) = (self.kid(k, 0), self.kid(k, 1));
        let (AN::Lam(a, r), AN::Lam(b, body)) = (self.node(f), self.node(self.kid(f, 0))) else { crate::fail!("print", "a pattern lacks its λ") };
        let (ua, ub) = (a != b && self.uses_var(r, a), self.uses_var(body, b));
        let mut x = h;
        while self.plain(x) && matches!(self.node(x), AN::Proj(..)) { x = self.kid(x, 0) }
        let lets = self.has_lets(f) || self.has_lets(self.kid(f, 0));
        if !(ua && ub) && !lets && (!ua && !ub || matches!(self.node(x), AN::Var(_))) {
            let mut old = vec![];
            if ua || ub {
                let (s, line) = (std::mem::take(&mut self.s), std::mem::take(&mut self.line));
                self.term(h, ARG);
                let path = std::mem::replace(&mut self.s, s) + if ua { ".0" } else { ".1" };
                self.line = line;
                old.push(self.set(if ua { a } else { b }, path.into()));
            }
            self.term(self.kid(self.kid(f, 0), 0), prec);
            return self.unset(old);
        }
        self.paren(prec > TOP, |p| p.patterns(f, 2, 1, |p, xs| {
            if p.share && p.s.len() - p.line > p.indent && !p.s.ends_with('(') { p.newline() }
            p.put("let ("); p.put(&xs.join(", ")); p.put(") = "); p.term(h, TOP); p.put(" in"); p.gap()
        }))
    }
    /// tuples: 1, a variable that is only taken apart is a pattern; 2, and further λs join.
    fn patterns(&mut self, mut k: u32, n: usize, tuples: u8, pattern: impl FnOnce(&mut Self, &[Rc<str>])) {
        let (mark, mut ks, mut names, beside): (_, _, Vec<Rc<str>>, _) = (self.trail.len(), vec![], vec![], std::mem::take(&mut self.beside));
        if k & ATOM == 0 && self.keys[k as usize].wall {
            assert!(!self.has_lets(k) || n > 0);
            ks.push((k, None));
            k = self.kid(k, 0);
        }
        for _ in 0..n {
            let AN::Lam(v, b) = self.node(k) else { crate::fail!("print", "a pattern lacks its λ") };
            let s = if self.uses_var(b, v) { self.fresh_over(v, b, &[&names[..], &beside[..]].concat()) } else { "_".into() };
            names.push(s.clone()); ks.push((k, Some((v, s))));
            k = self.kid(k, 0);
        }
        while tuples > 0 {
            let next = |p: &mut Self, k: u32| { let AN::Lam(v, b) = p.node(k) else { unreachable!() }; let s: Rc<str> = if p.uses_var(b, v) { p.fresh_var(v) } else { "_".into() }; (s.clone(), (k, Some((v, s)))) };
            if tuples > 1 && self.plain(k) && !self.keys[k as usize].typed && matches!(self.node(k), AN::Lam(..)) { let (s, e) = next(self, k); names.push(s); ks.push(e); k = self.kid(k, 0); continue }
            if !self.is_split(k) { break }
            let (AN::Var(w), f) = (self.node(self.kid(k, 0)), self.kid(k, 1)) else { break };
            let Some(old) = ks.iter().rev().find_map(|e| e.1.as_ref().filter(|x| x.0 == w)).map(|x| x.1.clone()) else { break };
            if self.uses_var(self.keys[f as usize].node, w) { break }
            let (a, e) = next(self, f);
            ks.push(e);
            let (b, e) = next(self, self.kid(f, 0));
            ks.push(e);
            let tuple = format!("({a}, {b})");
            for x in &mut names {
                let at = x.match_indices(&*old).find(|m| x[..m.0].chars().last().is_none_or(|c| "( ".contains(c)) && x[m.0 + old.len()..].chars().next().is_none_or(|c| "),".contains(c))).map(|m| m.0);
                if let Some(i) = at { *x = format!("{}{tuple}{}", &x[..i], &x[i + old.len()..]).into(); break }
            }
            k = self.kid(self.kid(f, 0), 0);
