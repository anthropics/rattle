// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The readable text: levels, implicit arguments and instances that antt finds again are left out.
use crate::out::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, OnceLock, RwLock};

/// Where a binder stands in a type: bare, or under an argument of a name (the flag: counted among the explicit places).
enum Occ { At(u8), Under(Arc<str>, u8, bool, Vec<Occ>) }
#[derive(Default)]
struct Place {
    name: String, mode: Option<Mode>,
    /// in the whole type, and behind its arrows
    occ: Vec<Occ>, cod: Vec<Occ>, arrows: u8,
    /// for each arrow: the binder that is its domain
    doms: Vec<Option<u8>>,
    /// the levels that the type shows: as its universe, and at its head
    sort: u64, at_head: Option<(Arc<str>, Vec<u64>)>,
    /// the same at the heads of the head's arguments
    below: Vec<(u8, Arc<str>, Vec<u64>)>,
    class: Option<Arc<str>>,
}
impl Place {
    fn shown_below(&self, at: impl Fn(u8) -> bool) -> u64 {
        self.below.iter().filter(|b| at(b.0)).fold(0, |m, b| { let shows = tele(&b.1).map_or(0, |t| if t.former { !0 } else if t.abbrev { t.shows } else { 0 }); b.2.iter().enumerate().fold(m, |m, (i, l)| if shows >> i.min(63) & 1 == 1 { m | l } else { m }) })
    }
    fn shown(&self) -> u64 {
        let Some((g, ls)) = &self.at_head else { return 0 };
        let shows = tele(g).filter(|t| t.abbrev && !t.former).map_or(!0, |t| t.shows);
        ls.iter().enumerate().fold(0, |m, (i, l)| if shows >> i.min(63) & 1 == 1 { m | l } else { m })
    }
}
#[derive(Default)]
pub struct Tele {
    places: Vec<Place>, res: Place, body: Vec<Occ>, head: Option<Arc<str>>,
    levels: usize, former: bool, /** a former by being shut */ shut: bool, abbrev: bool, pub instance: bool,
    /// label, the head of its type, and the projection function
    fields: Vec<(String, Option<Arc<str>>, Option<String>)>,
    /// It is the field of this name of the argument at this place.
    proj: Option<(usize, String)>,
    /// It makes a record: the labels, each with the place of its argument.
    mk: Vec<(String, usize)>,
    cats: Vec<(usize, usize, usize, usize)>,
    /// the levels that its body shows
    shows: u64,
    /// Unfolded, it is stuck on an argument.
    flex: bool, proof: bool,
    /// A connective: unfolded too it shows its arguments.
    fixed: bool,
    /// while names are still registered, and after
    masks: [OnceLock<Masks>; 2],
}
pub static REGISTERED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
struct Masks { rigid: Vec<u64>, cod: Vec<u64>, res: u64, through: u64, /** under record and data types alone */ said: u64, plainly: u64 }
/// The instance takes this premise from the goal.
pub fn said(name: &str, binder: &str) -> bool { crate::inst::said_proof(name, binder) || tele(name).is_some_and(|t| t.places.iter().position(|p| p.name == binder).is_some_and(|i| t.masks().said >> i & 1 == 1)) }
#[repr(align(64))]
#[derive(Default)]
struct Shard(RwLock<Map<Arc<str>, Arc<Tele>>>);
static REG: LazyLock<Vec<Shard>> = LazyLock::new(|| (0..1024).map(|_| Shard::default()).collect());
fn reg(name: &str) -> &'static RwLock<Map<Arc<str>, Arc<Tele>>> { &REG[name.bytes().fold(7usize, |h, b| h.wrapping_mul(131).wrapping_add(b as usize)) % 1021].0 }
/// A call that lacks explicit arguments and has left something out means another thing at each use.
pub fn open_call(name: &str, levels: bool, named: usize, explicit: usize) -> bool {
    tele(name).is_some_and(|t| { let n = t.places.iter().filter(|p| p.mode == Some(Mode::Explicit)).count(); explicit < n && (named < t.places.len() - n || !levels && t.levels > 0) })
}
/// What a call of this name gives: p a proof, t a type, proposition or instance, d data.
pub fn gives(name: &str) -> char { tele(name).map_or('d', |t| if t.instance || t.head.as_deref().is_none_or(|h| h == "Ω") && !t.proof { 't' } else if t.proof { 'p' } else { 'd' }) }
pub fn tele(name: &str) -> Option<Arc<Tele>> { reg(name).read().unwrap().get(name).cloned() }
impl Tele {
    fn masks(&self) -> &Masks {
        fn eval(os: &[Occ]) -> u64 {
            os.iter().fold(0, |m, o| m | match o {
                Occ::At(j) => 1 << j,
                Occ::Under(g, i, explicit, below) => match tele(g) {
                    Some(t) => {
                        let i = if *explicit { t.places.iter().enumerate().filter(|p| p.1.mode == Some(Mode::Explicit)).nth(*i as usize).map_or(64, |p| p.0) } else { *i as usize };
                        if t.former || i < 64 && t.abbrev && t.masks().through >> i & 1 == 1 { eval(below) } else { 0 }
                    }
                    None => if crate::names::is_ctor(g) || crate::rec::is_raw(g) || matches!(&**g, "suc" | "zero") { eval(below) } else { 0 },
                },
            })
        }
        fn strict(os: &[Occ]) -> u64 {
            os.iter().fold(0, |m, o| m | match o {
                Occ::At(j) => 1 << j,
                Occ::Under(g, i, false, below) => tele(g).map_or(0, |t| if t.former && !t.shut || *i < 64 && t.abbrev && t.masks().plainly >> i & 1 == 1 { strict(below) } else { 0 }),
                _ => 0,
            })
        }
        thread_local!(static BUSY: std::cell::RefCell<Vec<usize>> = Default::default());
        static NONE: Masks = Masks { rigid: vec![], cod: vec![], res: 0, through: 0, said: 0, plainly: 0 };
        let cell = &self.masks[REGISTERED.load(std::sync::atomic::Ordering::Relaxed) as usize];
        if let Some(m) = cell.get() { return m }
        let me = self as *const Tele as usize;
        if BUSY.with(|b| b.borrow().contains(&me)) { return &NONE }
        BUSY.with(|b| b.borrow_mut().push(me));
        let m = Masks {
            rigid: self.places.iter().map(|p| eval(&p.occ)).collect(), cod: self.places.iter().map(|p| eval(&p.cod)).collect(), res: eval(&self.res.occ),
            through: if self.former { !0 } else if self.abbrev { eval(&self.body) } else { 0 },
            said: if self.instance { strict(&self.res.occ) } else { 0 }, plainly: if self.abbrev { strict(&self.body) } else { 0 },
        };
        BUSY.with(|b| b.borrow_mut().pop());
        cell.get_or_init(|| m)
    }
}
fn spine(o: &Out, mut a: A) -> (A, Vec<(Mode, Sym, A)>) {
    let mut xs = vec![];
    loop { match o.n(a) { AN::App(f, x) => { xs.push((Mode::Explicit, 0, x)); a = f } AN::Named(f, m, l, x) => { xs.push((m, l, x)); a = f } _ => break } }
    xs.reverse();
    (a, xs)
}
fn type_head(o: &Out, mut t: A) -> Option<Arc<str>> {
    while let AN::Pi(_, _, _, b) = o.n(t) { t = b }
    match o.n(spine(o, t).0) { AN::Global(g, _) => Some(o.text(g).into()), _ => None }
}
struct Walk<'a> { o: &'a Out, vars: Vec<V>, levels: &'a [String], local: Vec<V>, fuel: u32, parsed: bool }
impl Walk<'_> {
    fn occ(&mut self, a: A, r: &mut Vec<Occ>) {
        if self.fuel == 0 { return }
        self.fuel -= 1;
        let o = self.o;
        match o.n(a) {
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) | AN::TLam(v, t, b) => { self.occ(t, r); self.local.push(v); self.occ(b, r); self.local.pop(); }
            AN::Lam(v, b) => { self.local.push(v); self.occ(b, r); self.local.pop(); }
            AN::Record(_, xs) | AN::Tuple(xs) => for &x in &o.lists[xs as usize] { self.occ(x, r) },
            AN::Ann(_, e) => self.occ(e, r),
            AN::Var(_) | AN::App(..) | AN::Named(..) => {
                let (h, xs) = spine(o, a);
                match o.n(h) {
                    AN::Var(v) if self.local.contains(&v) => for x in xs { self.occ(x.2, r) },
                    AN::Var(v) => if let Some(j) = self.vars.iter().rposition(|&w| w == v) {
                        let vs: Vec<V> = xs.iter().filter_map(|x| match o.n(x.2) { AN::Var(w) if self.local.contains(&w) => Some(w), _ => None }).collect();
                        if vs.len() == xs.len() && (1..vs.len()).all(|i| !vs[..i].contains(&vs[i])) { r.push(Occ::At(j as u8)) }
                    },
                    AN::Global(g, _) => {
                        let g: Arc<str> = o.text(g).into();
                        for (i, x) in xs.iter().enumerate() { let mut below = vec![]; self.occ(x.2, &mut below); if !below.is_empty() { r.push(Occ::Under(g.clone(), i.min(64) as u8, self.parsed, below)) } }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    fn level(&self, l: &str) -> u64 { self.levels.iter().position(|x| x == l.trim_matches(['(', ')', ' ']).trim_end_matches(" + 1")).map_or(0, |i| 1 << i) }
    fn place(&mut self, name: &str, mode: Option<Mode>, t: A) -> Place {
        let o = self.o;
        let mut p = Place { name: name.into(), mode, class: if mode == Some(Mode::Inst) { type_head(o, t) } else { None }, ..Default::default() };
        self.fuel = 300; self.occ(t, &mut p.occ);
        let mut c = t;
        while let AN::Pi(_, v, d, b) = o.n(c) {
            p.doms.push(match o.n(d) { AN::Var(w) => self.vars.iter().rposition(|&x| x == w).map(|j| j as u8), _ => None });
            p.arrows = p.arrows.saturating_add(1); self.local.push(v); c = b
        }
        if p.arrows > 0 { self.fuel = 300; self.occ(c, &mut p.cod); self.local.clear() }
        match o.n(spine(o, c).0) { AN::Univ(l) => p.sort = self.level(o.text(l)), AN::Global(g, l) if !o.text(l).is_empty() => p.at_head = Some((o.text(g).into(), o.text(l).split(',').map(|x| self.level(x)).collect())), _ => {} }
        for (i, x) in spine(o, c).1.into_iter().enumerate() { if let AN::Global(g, l) = o.n(spine(o, x.2).0) { if !o.text(l).is_empty() { p.below.push((i as u8, o.text(g).into(), o.text(l).split(',').map(|x| self.level(x)).collect())) } } }
        p
    }
}
fn make(o: &Out, s: &Slot, parsed: bool) -> Option<Tele> {
    let mut bs: Vec<(String, Mode, V, A)> = s.binders.iter().map(|b| (b.name.clone(), b.mode, b.var, b.ty)).collect();
    let mut r = s.result;
    while let AN::Pi(m, v, t, b) = o.n(r) { bs.push((o.text(o.vars[v as usize].hint).into(), m, v, t)); r = b }
    if bs.len() > 60 || s.levels.len() > 60 { return None }
    let mut w = Walk { o, vars: vec![], levels: &s.levels, local: vec![], fuel: 0, parsed };
    let mut t = Tele { levels: s.levels.len(), instance: s.instance, abbrev: s.abbrev && s.unfolding.is_empty(), head: type_head(o, r), ..Default::default() };
    t.proof = matches!(s.kind, "thm" | "aux") || parsed && matches!(t.head.as_deref(), Some("El" | "◌≡◌" | "◌≐◌" | "◌↔◌" | "Path" | "∥◌∥₁" | "¬◌" | "⊥"));
    for b in &bs { let p = w.place(&b.0, Some(b.1), b.3); t.places.push(p); w.vars.push(b.2) }
    t.res = w.place("", None, r);
    for (i, b) in bs.iter().enumerate() {
        let (Mode::Explicit, AN::App(g, c)) = (b.1, o.n(b.3)) else { continue };
        let (AN::Global(g, l), AN::Var(c)) = (o.n(g), o.n(c)) else { continue };
        let at = |x: &str| s.levels.iter().position(|y| y == x);
        if let ("Category", Some((Some(v), Some(u))), Some(c)) = (o.text(g), o.text(l).split_once(", ").map(|x| (at(x.1), at(x.0))), w.vars.iter().position(|&x| x == c)) { t.cats.push((i, v, u, c)) }
    }
    // antt compares the calls of a shut definition by their arguments
    if !parsed && !s.abbrev && s.kind == "def" && !s.name.ends_with("-coded") { (t.former, t.shut) = (true, true) }
    if parsed && matches!(&*s.name, "∀ᵖ" | "∃ᵖ" | "◌∧ᵖ◌" | "◌∨ᵖ◌" | "◌↔ᵖ◌" | "◌≡ᵖ◌" | "Nonemptyᵖ") { (t.former, t.shut, t.fixed) = (true, true, true) }
    if parsed && !s.abbrev && matches!(&*s.name, "◌≤ᵖ◌" | "◌<ᵖ◌" | "◌∣ᵖ◌" | "◌∈ᵖ◌" | "◌⊆ₗᵖ◌" | "◌⊂ₗᵖ◌") { (t.former, t.shut) = (true, true) }
    match &s.body {
        Body::Term(b) if t.abbrev => {
            let (mut b, mut k) = (*b, s.binders.len());
            while let (AN::Lam(v, x), true) = (o.n(b), k < w.vars.len()) { w.vars[k] = v; k += 1; b = x }
            if let AN::Record(ls, xs) = o.n(b) {
                let at = |x: A| w.vars.iter().position(|&v| o.n(x) == AN::Var(v));
                t.mk = o.lists[ls as usize].iter().zip(&o.lists[xs as usize]).filter_map(|(&l, &x)| Some((o.text(l).to_string(), at(x)?))).collect();
            }
            let (h, xs) = spine(o, b);
            if let AN::Proj(x, l) = o.n(h) {
                if let Some(k) = w.vars.iter().position(|&v| o.n(x) == AN::Var(v)).filter(|&k| bs[k].1 != Mode::Implicit && k + 1 + xs.len() <= bs.len() && bs[k + 1..].iter().all(|b| b.1 == Mode::Explicit)) {
                    if xs.iter().enumerate().all(|(i, y)| o.n(y.2) == AN::Var(w.vars[k + 1 + i])) && k + 1 + xs.len() >= s.binders.len() { t.proj = Some((k, o.text(l).into())) }
                }
            }
            let (mut todo, mut seen) = (vec![b], Set::default());
            while let (Some(a), true) = (todo.pop(), seen.len() < 400) { if a != NONE && seen.insert(a) { let n = o.n(a); if let AN::Global(_, l) | AN::Univ(l) = n { t.shows |= o.text(l).split(',').fold(0, |m, x| m | w.level(x)) } o.parts(n, |x| todo.push(x)); } }
            for p in &t.places { t.shows |= p.sort }
            if parsed { t.shows = !0 }
            w.fuel = 300; let mut r = vec![]; w.occ(b, &mut r); t.body = r
        }
        Body::Term(b) if t.shut => {
            let (mut b, mut k) = (*b, s.binders.len());
            while let (AN::Lam(v, x), true) = (o.n(b), k < w.vars.len()) { w.vars[k] = v; k += 1; b = x }
            let mut h = b;
            loop { h = spine(o, h).0; match o.n(h) { AN::Proj(x, _) => h = x, _ => break } }
            t.flex = matches!(o.n(h), AN::Var(_) | AN::Elim(..)) && h != b;
            w.fuel = 300; let mut r = vec![]; w.occ(b, &mut r); t.body = r
        }
        Body::Data { .. } => t.former = true,
        Body::Record(fs) => {
            t.former = true;
            let lean = crate::env::find(&s.lean).and_then(|c| match &crate::env::decl(c).kind { crate::env::Kind::Ind(i) => i.fields.as_ref().filter(|f| f.len() == fs.len()), _ => None });
            for (i, f) in fs.iter().enumerate() {
                let p = lean.and_then(|l| crate::env::find(&format!("{}.{}", s.lean, crate::env::show(l[i])))).map(|c| crate::base::item_name(c, "main"));
                t.fields.push((f.0.clone(), type_head(o, f.2), p))
            }
        }
        _ => {}
    }
    Some(t)
}
/// Every slot, with its final marks, before any is made readable.
static LINES: LazyLock<RwLock<Map<String, (Vec<String>, bool)>>> = LazyLock::new(Default::default);
/// The same line in fewer names: an abbrev with a line unfolds where that line does, and a definition brings its own line.
pub fn short_line(line: &[String]) -> Vec<String> {
    let t = LINES.read().unwrap();
    let (mut r, mut todo): (Vec<String>, Vec<&String>) = (vec![], line.iter().collect());
    while let Some(n) = todo.pop() { match t.get(n) { Some((l, true)) => todo.extend(l), _ => if !r.contains(n) { r.push(n.clone()) } } }
    let (mut below, mut todo): (Set<&String>, Vec<&String>) = (Set::default(), r.iter().flat_map(|n| t.get(n)).flat_map(|l| &l.0).collect());
    while let Some(n) = todo.pop() { if below.insert(n) { todo.extend(t.get(n).iter().flat_map(|l| &l.0)) } }
    let mut r: Vec<String> = r.iter().filter(|n| !below.contains(n)).cloned().collect();
    r.sort();
    r
}
pub fn register(o: &Out, s: &Slot) {
    if let (Body::Record(_), true) = (&s.body, crate::env::find(&s.lean).and_then(crate::base::made).is_some() && crate::base::twin_home(&s.name).is_some()) {
        return register(o, &Slot { body: Body::Data { params: s.binders.len(), ctors: vec![] }, ..s.clone() })
    }
    if s.kind == "def" && s.mutual == 0 && !s.unfolding.is_empty() { LINES.write().unwrap().insert(s.name.clone(), (s.unfolding.clone(), s.abbrev)); }
    if matches!(s.body, Body::Record(_) | Body::Data { .. }) && crate::env::find(&s.lean).is_some_and(|c| crate::env::decl(c).class) { CLASSES.write().unwrap().insert(s.name.clone()); }
    if s.instance {
        let mut r = s.result;
        while let AN::Pi(_, _, _, b) = o.n(r) { r = b }
        let (h, xs) = spine(o, r);
        if let AN::Global(k, _) = o.n(h) { for x in xs { if let Some(d) = type_head(o, x.2) { ABOUT.write().unwrap().entry(d).or_default().insert(o.text(k).into()); } } }
    }
    if let Some(t) = make(o, s, false) { reg(&s.name).write().unwrap().insert(s.name.as_str().into(), Arc::new(t)); }
}
/// A shut type that hides its arguments once it unfolds.
pub fn flex(name: &str) -> bool { tele(name).is_some_and(|t| t.flex && t.head.is_none()) }
/// For a name, the classes that have an instance at it.
static ABOUT: LazyLock<RwLock<Map<Arc<str>, Set<Arc<str>>>>> = LazyLock::new(Default::default);
/// What a body's line opens, and the classes whose look-ups an instance stops there, since it fits anything.
fn opened(line: &[String]) -> (Set<String>, Set<Arc<str>>) {
    let (lines, about) = (LINES.read().unwrap(), ABOUT.read().unwrap());
    let (mut open, mut todo): (Set<String>, Vec<&String>) = (Set::default(), line.iter().collect());
    while let Some(n) = todo.pop() { if open.insert(n.clone()) { todo.extend(lines.get(n).iter().flat_map(|l| &l.0)) } }
    open.retain(|n| tele(n).is_some_and(|t| t.shut && !t.fixed));
    let stopped = open.iter().filter(|n| tele(n).is_some_and(|t| t.flex)).flat_map(|n| about.get(n.as_str())).flatten().cloned().collect();
    (open, stopped)
}
/// The masks where these definitions unfold.
fn masks_under(t: &Tele, open: &Set<String>, memo: &mut Map<Arc<str>, u64>) -> Masks {
    fn eval(os: &[Occ], open: &Set<String>, memo: &mut Map<Arc<str>, u64>) -> u64 {
        let mut m = 0;
        for o in os {
            m |= match o {
                Occ::At(j) => 1 << j,
                Occ::Under(g, i, explicit, below) => match tele(g) {
                    Some(t) => {
                        let i = if *explicit { t.places.iter().enumerate().filter(|p| p.1.mode == Some(Mode::Explicit)).nth(*i as usize).map_or(64, |p| p.0) } else { *i as usize };
                        let through = if t.former && !open.contains(&**g) { !0 } else if !t.former && !t.abbrev { 0 } else if let Some(&x) = memo.get(g) { x } else { memo.insert(g.clone(), 0); let x = eval(&t.body, open, memo); memo.insert(g.clone(), x); x };
                        if through == !0 || i < 64 && through >> i & 1 == 1 { eval(below, open, memo) } else { 0 }
                    }
                    None => if crate::names::is_ctor(g) || crate::rec::is_raw(g) || matches!(&**g, "suc" | "zero") { eval(below, open, memo) } else { 0 },
                },
            }
        }
        m
    }
    Masks { rigid: t.places.iter().map(|p| eval(&p.occ, open, memo)).collect(), cod: t.places.iter().map(|p| eval(&p.cod, open, memo)).collect(), res: eval(&t.res.occ, open, memo), through: 0, said: 0, plainly: 0 }
}
static CLASSES: LazyLock<RwLock<Set<String>>> = LazyLock::new(Default::default);

// The signatures that are written by hand. A rough reading: operators have one precedence.
struct Read<'a> { o: Out, t: Vec<&'a str>, i: usize, scope: Vec<(&'a str, V)>, me: &'a str }
fn tokens(s: &str) -> Vec<&str> {
    let (mut r, mut from) = (vec![], None);
    for (i, c) in s.char_indices() {
        let mark = "(){}⦃⦄.;,".contains(c);
        if c.is_whitespace() || mark { if let Some(f) = from.take() { r.push(&s[f..i]) } if mark { r.push(&s[i..i + c.len_utf8()]) } } else if from.is_none() { from = Some(i) }
    }
    if let Some(f) = from { r.push(&s[f..]) }
    r
}
impl<'a> Read<'a> {
    fn peek(&self, k: usize) -> &'a str { self.t.get(self.i + k).copied().unwrap_or("") }
    fn group(&self) -> Option<usize> {
        if !matches!(self.peek(0), "(" | "{" | "⦃") { return None }
        let n = (1..).take_while(|&k| !matches!(self.peek(k), ":" | "(" | ")" | "{" | "}" | "⦃" | "⦄" | "" | "=" | "." | "," | "→" | "λ")).count();
        if n > 0 && self.peek(n + 1) == ":" { Some(n) } else { None }
    }
    fn skip(&mut self) { let mut d = 0; loop { match self.peek(0) { "(" | "{" | "⦃" | "[" => d += 1, ")" | "}" | "⦄" | "]" => d -= 1, "" => return, _ => {} } self.i += 1; if d <= 0 { return } } }
    fn binders(&mut self) -> Vec<Binder> {
        let mut r = vec![];
        while let Some(n) = self.group() {
            let mode = match self.peek(0) { "(" => Mode::Explicit, "{" => Mode::Implicit, _ => Mode::Inst };
            let names: Vec<&str> = (1..=n).map(|k| self.peek(k)).collect();
            self.i += n + 2;
            let ty = self.term();
            self.i += 1;
            for x in names { let var = self.o.new_var(x, 0); self.scope.push((x, var)); r.push(Binder { mode, name: x.into(), var, ty }) }
        }
        r
    }
    fn term(&mut self) -> A {
        let mark = self.scope.len();
        let r = if self.peek(0) == "λ" {
            self.i += 1;
            let mut vs = vec![];
            while !matches!(self.peek(0), "." | "") { if self.group().is_some() { vs.extend(self.binders().iter().map(|b| b.var)) } else { let x = self.peek(0); let v = self.o.new_var(x, 0); self.scope.push((x, v)); vs.push(v); self.i += 1 } }
            self.i += 1;
            let b = self.term();
            self.o.lams(&vs, b)
        } else if self.group().is_some() {
            let bs = self.binders();
            let sigma = self.peek(0) == "×";
            self.i += 1;
            let b = self.term();
            bs.iter().rev().fold(b, |b, x| self.o.mk(if sigma { AN::Sigma(x.var, x.ty, b) } else { AN::Pi(x.mode, x.var, x.ty, b) }))
        } else {
            let a = self.ops();
            if self.peek(0) == "→" { self.i += 1; let v = self.o.new_var("_", 0); let b = self.term(); self.o.mk(AN::Pi(Mode::Explicit, v, a, b)) } else { a }
        };
        self.scope.truncate(mark);
        r
    }
    fn known(&self, s: &str) -> bool { reg(s).read().unwrap().contains_key(s) }
    fn ops(&mut self) -> A {
        let x = self.peek(0);
        if self.known(&format!("{x}◌")) { self.i += 1; let a = self.ops(); return self.o.call(&format!("{x}◌"), "", &[a]) }
        let mut a = self.app();
        loop {
            let x = self.peek(0);
            if x == "×" { self.i += 1; let v = self.o.new_var("_", 0); let b = if self.group().is_some() { self.term() } else { self.ops() }; a = self.o.mk(AN::Sigma(v, a, b)) }
            else if self.known(&format!("◌{x}◌")) { self.i += 1; let b = self.ops(); a = self.o.call(&format!("◌{x}◌"), "", &[a, b]) }
            else if self.known(&format!("◌{x}")) { self.i += 1; a = self.o.call(&format!("◌{x}"), "", &[a]) }
            else { return a }
        }
    }
    fn ends(&self) -> bool { let x = self.peek(0); matches!(x, ")" | "}" | "⦄" | "" | "→" | "×" | "," | ";" | "=" | "where" | ":" | "]" | "|" | "∥₁" | "⟫" | "∣₁" | "in") || self.known(&format!("◌{x}◌")) || self.known(&format!("◌{x}")) }
    fn app(&mut self) -> A {
        if self.peek(0) == "Type" { self.i += 1; let from = self.i; self.skip(); let l = self.t[from..self.i].join(" "); return self.o.univ(&l) }
        let mut f = self.atom();
        while !self.ends() {
            match self.peek(0) {
                "{" | "⦃" => {
                    let from = self.i;
                    self.skip();
                    if let (AN::Global(g, _), false) = (self.o.n(f), self.t[from..self.i].contains(&"=")) { let l = self.o.sym(&self.t[from + 1..self.i - 1].join(" ")); f = self.o.mk(AN::Global(g, l)) }
                }
                "[" => self.skip(),
                "λ" => { let x = self.term(); f = self.o.app(f, x) }
                _ => { let x = self.atom(); f = self.o.app(f, x) }
            }
        }
        f
    }
    fn atom(&mut self) -> A {
        let x = self.peek(0);
        self.i += 1;
        let mut a = match x {
            "(" => { let mut xs = vec![self.term()]; while self.peek(0) == "," { self.i += 1; xs.push(self.term()) } self.i += 1; if xs.len() == 1 { xs[0] } else { self.o.tuple(&xs) } }
            "∥" | "⟪" => { let t = self.term(); self.i += 1; self.o.call(if x == "∥" { "∥◌∥₁" } else { "⟪◌⟫" }, "", &[t]) }
            "record" => { self.i += 1; let mut xs = vec![]; let mut ls = vec![]; while self.peek(1) == "=" { let l = self.peek(0); ls.push(self.o.sym(l)); self.i += 2; xs.push(self.term()); if self.peek(0) == ";" { self.i += 1 } } self.i += 1; let (l, x) = (self.o.list(&ls), self.o.list(&xs)); self.o.mk(AN::Record(l, x)) }
            _ => match self.scope.iter().rfind(|s| s.0 == x) { Some(s) => { let v = s.1; self.o.var(v) } None => self.o.global(x, "") },
        };
        while self.peek(0) == "." { let l = self.peek(1); self.i += 2; a = match self.o.n(a) { AN::Global(..) => self.o.global(if l == self.me { "⋆" } else { l }, ""), _ => self.o.proj(a, l) } }
        a
    }
}
static PRIM: &str = "pub record Unit {ℓ} : Type ℓ where\nabbrev pub tt {ℓ} : Unit {ℓ}\npub data ⋆ : Type 0 where\npub data ⊥ : Type 0 where\nabbrev pub absurd {ℓ} : {A : Type ℓ} → ⊥ → A\nabbrev pub ¬◌ {ℓ} : Type ℓ → Type ℓ\npub data ∥◌∥₁ {ℓ} (A : Type ℓ) : Type ℓ where\nabbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nabbrev pub IsProp {ℓ} : Type ℓ → Type ℓ\nabbrev pub IsSet {ℓ} : Type ℓ → Type ℓ\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\nabbrev pub ◌≢◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\nabbrev pub ◌↔◌ {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\nabbrev pub ◌≃◌ {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\nabbrev pub ◌&&◌ : Bool → Bool → Bool\nabbrev pub ◌||◌ : Bool → Bool → Bool\nabbrev pub ◌∨₁◌ {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\npub data ◌⊎◌ {ℓ κ} (A : Type ℓ) (B : Type κ) : Type (ℓ ⊔ κ) where\npub data ℕ : Type 0 where\npub data Bool : Type 0 where\npub data List {ℓ} (A : Type ℓ) : Type ℓ where\npub data Option {ℓ} (A : Type ℓ) : Type ℓ where\npub refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\npub sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a\n";
/// Registers the pub declarations at the top level of a text.
pub fn read_text(text: &str) {
    let lines: Vec<&str> = text.lines().map(|l| if l.trim_start().starts_with("--") { "" } else { l.split(" -- ").next().unwrap() }).collect();
    let block = |k: usize| { let n = lines[k + 1..].iter().take_while(|l| l.starts_with(' ')).count(); (lines[k..=k + n].join("\n"), k + n + 1) };
    let mut k = 0;
    while k < lines.len() {
        let (sig, next) = block(k);
        k = next;
        let t = tokens(&sig);
        let m = t.iter().take_while(|x| matches!(**x, "instance" | "pattern" | "unfoldable" | "abbrev" | "axiom" | "pub")).count();
        if m == 0 || t[m - 1] != "pub" || t.len() < m + 3 || matches!(t[m], "from" | "use" | "mod" | "open" | "ruleset") { continue }
        let word = t[m];
        let former = matches!(word, "data" | "record");
        let (abbrev, instance) = (t[..m].contains(&"abbrev"), t[0] == "instance");
        let mut r = Read { o: Out::default(), t, i: m + former as usize, scope: vec![], me: "" };
        let name = r.peek(0).to_string();
        r.i += 1;
        let mut levels: Vec<String> = vec![];
        if r.peek(0) == "{" && r.group().is_none() {
            let from = r.i;
            r.skip();
            let mut skip = false;
            for &x in &r.t[from + 1..r.i - 1] { match x { "(" => {} ")" => skip = false, "≥" => skip = true, x => if !skip { levels.push(x.into()) } } }
        }
        let mut binders = r.binders();
        r.i += 1;
        let more = r.binders();
        if !more.is_empty() { r.i += 1; binders.extend(more) }
        let result = r.term();
        let lined = k < lines.len() && lines[k].starts_with("unfolding");
        let mut s = Slot { name: name.clone(), lean: String::new(), kind: "def", levels, binders, result, body: Body::Hole, abbrev, instance, unfolding: if lined { vec![String::new()] } else { vec![] }, mutual: 0 };
        if former { s.body = Body::Data { params: 0, ctors: vec![] } }
        let clause = if abbrev && !lined && k < lines.len() && !lines[k].is_empty() && !std::ptr::eq(text, PRIM) { block(k).0 } else { String::new() };
        let ct = tokens(&clause);
        let eq = (0..ct.len()).find(|&i| ct[i] == "=" && ct[..i].iter().filter(|x| matches!(**x, "{" | "⦃" | "(")).count() == ct[..i].iter().filter(|x| matches!(**x, "}" | "⦄" | ")")).count());
        if let Some(eq) = eq {
            let mut c = result;
            while let AN::Pi(mode, var, ty, b) = r.o.n(c) { s.binders.push(Binder { mode, name: r.o.text(r.o.vars[var as usize].hint).into(), var, ty }); c = b }
            s.result = c;
            let (parts, mut next, mut i): (Vec<&str>, usize, usize) = (name.split('◌').collect(), 0, 0);
            let mut scope: Vec<(&str, V)> = r.scope.clone();
            while i < eq {
                let x = ct[i];
                if matches!(x, "{" | "⦃") {
                    let named = ct[i + 2] == "=";
                    if let Some(b) = s.binders.iter().find(|b| b.name == ct[i + 1]) { scope.push((ct[if named { i + 3 } else { i + 1 }], b.var)) }
                    i += if named { 5 } else { 3 };
                    continue;
                }
                if x != name && !parts.contains(&x) {
                    while next < s.binders.len() && s.binders[next].mode != Mode::Explicit { next += 1 }
                    if let Some(b) = s.binders.get(next) { scope.push((x, b.var)) }
                    next += 1;
                }
                i += 1;
            }
            let rest: Vec<V> = s.binders.iter().skip(next).filter(|b| b.mode == Mode::Explicit).map(|b| b.var).collect();
            let mut q = Read { o: std::mem::take(&mut r.o), t: ct, i: eq + 1, scope, me: &name };
            let mut b = q.term();
            r.o = q.o;
            let mut vs = vec![];
            while let (AN::Lam(v, x), true) = (r.o.n(b), vs.len() < rest.len()) { vs.push(v); b = x }
            for (&v, &w) in vs.iter().zip(&rest) { let v = r.o.var(v); r.o.nodes[v as usize] = AN::Var(w) }
            for &w in &rest[vs.len()..] { let x = r.o.var(w); b = r.o.app(b, x) }
            s.body = Body::Term(b);
        }
        let Some(mut t) = make(&r.o, &s, true) else { continue };
        if word == "record" { for l in sig.lines().skip(1) { let w = tokens(l); if w.len() > 3 && w[0] == "pub" && w[2] == ":" { t.fields.push((w[1].into(), Some(w[3].into()), None)) } } }
        // An abbrev for a type, or for a value of a record, shows its explicit arguments.
        let mut c = result;
        while let AN::Pi(_, _, _, b) = r.o.n(c) { c = b }
        if eq.is_none() { t.shows = !0 }
        if t.abbrev && eq.is_none() && matches!(r.o.n(c), AN::Univ(_)) { t.body = t.places.iter().enumerate().filter(|p| p.1.mode != Some(Mode::Inst)).map(|p| Occ::At(p.0 as u8)).collect() }
        reg(&name).write().unwrap().insert(name.as_str().into(), Arc::new(t));
    }
}
/// The base's files; twice, so that operators are known.
pub fn read_base(dirs: &[String]) {
    fn walk(d: &std::path::Path, r: &mut Vec<String>) { let Ok(l) = std::fs::read_dir(d) else { return }; let mut l: Vec<_> = l.flatten().map(|e| e.path()).collect(); l.sort_by_key(|p| (!p.is_dir(), p.clone())); for p in l { if ["SolverAdapter", "src/Link"].iter().any(|x| p.to_string_lossy().contains(x)) { continue } if p.is_dir() { walk(&p, r) } else if p.extension().is_some_and(|x| x == "antt") { r.push(std::fs::read_to_string(p).unwrap()) } } }
    // a folder's own files come last: their names win
    let mut texts = vec![];
    for d in dirs { walk(std::path::Path::new(d), &mut texts) }
    for _ in 0..2 { read_text(PRIM); read_text(crate::dec::SIGS); for t in &texts { read_text(t) } read_text(crate::dec_arith::SIGS) }
    let mut classes = CLASSES.write().unwrap();
    classes.insert("Coded".into());
    for c in crate::items::all_constants() { if crate::env::decl(c).class { for r in crate::base::all(c) { if r.open == "data" { classes.insert(r.antt.clone()); } } } }
}

/// A field of a record that is written out is what it holds.
pub fn reduce(o: &mut Out, s: &mut Slot) {
    fn field(o: &Out, x: A, l: &str) -> Option<A> {
        let (h, xs) = spine(o, x);
        match o.n(h) {
            AN::Record(ls, vs) if xs.is_empty() => Some(o.lists[vs as usize][o.lists[ls as usize].iter().position(|&k| o.text(k) == l)?]),
            AN::Ann(_, e) if xs.is_empty() => field(o, e, l),
            AN::Global(g, _) => { let t = tele(o.text(g))?; if xs.len() != t.places.len() { return None } Some(xs[t.mk.iter().find(|m| m.0 == l)?.1].2) }
            _ => None,
        }
    }
    /// f at xs, if no variable is caught and a head is left.
    fn apply(o: &mut Out, mut f: A, xs: &[A]) -> Option<A> {
        let (mut by, mut k): (Map<V, A>, usize) = (Map::default(), 0);
        while let (AN::Lam(v, b), true) = (o.n(f), k < xs.len()) { by.insert(v, xs[k]); f = b; k += 1 }
        if k > 0 {
            let free = o.variables(&xs[..k]);
            let (mut todo, mut seen) = (vec![f], Set::default());
            while let Some(a) = todo.pop() { if a != NONE && seen.insert(a) { let n = o.n(a); if o.parts(n, |x| todo.push(x)).is_some_and(|v| !matches!(n, AN::Var(_)) && free.contains(&v)) { return None } } }
            f = o.subst(f, &by, 0, &mut Map::default());
        }
        if k < xs.len() && !o.inferable(f) { return None }
        Some(o.apps(f, &xs[k..]))
    }
    // inferred: the place gives it no type
    fn go(o: &mut Out, a: A, inferred: bool, seen: &mut Map<(A, bool), A>) -> A {
        let n = o.n(a);
        if matches!(n, AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole | AN::Raw(..)) { return a }
        if let Some(&r) = seen.get(&(a, inferred)) { return r }
        let r = match n {
            AN::App(..) | AN::Named(..) | AN::Proj(..) => {
                let (h, xs) = spine(o, a);
                let xs: Vec<(Mode, Sym, A)> = xs.into_iter().map(|x| (x.0, x.1, go(o, x.2, false, seen))).collect();
                let (h, at) = match o.n(h) {
                    AN::Proj(x, l) => { let x = go(o, x, true, seen); let f = field(o, x, o.text(l)); (o.mk(AN::Proj(x, l)), f.map(|f| (f, 0))) }
                    AN::Global(g, _) => (h, tele(o.text(g)).and_then(|t| { let (k, l) = t.proj.as_ref()?; Some((field(o, xs.get(*k)?.2, l)?, k + 1)) })),
                    _ => (go(o, h, true, seen), None),
                };
                let short = at.filter(|at| xs[at.1..].iter().all(|x| x.0 == Mode::Explicit)).and_then(|(f, k)| apply(o, f, &xs[k..].iter().map(|x| x.2).collect::<Vec<_>>())).filter(|&r| !inferred || o.inferable(r) || matches!(o.n(r), AN::Record(..)));
                match short { Some(r) => go(o, r, inferred, seen), None => xs.iter().fold(h, |f, x| o.mk(if x.0 == Mode::Explicit { AN::App(f, x.2) } else { AN::Named(f, x.0, x.1, x.2) })) }
            }
            AN::Elim(..) | AN::Let(..) | AN::Coe(..) | AN::Mark(..) => { let m = o.map(n, &mut |o, x| go(o, x, true, seen)); o.mk(m) }
            n => { let m = o.map(n, &mut |o, x| go(o, x, inferred, seen)); o.mk(m) }
        };
        seen.insert((a, inferred), r);
        r
    }
    let mut seen = Map::default();
    for b in &mut s.binders { b.ty = go(o, b.ty, true, &mut seen) }
    // not where the statement would come to t ≡ t
    let idle = |o: &Out, mut a: A| { while let AN::Pi(_, _, _, b) = o.n(a) { a = b } let eta = |mut x: A| { while let AN::Lam(v, b) | AN::TLam(v, _, b) = o.n(x) { match o.n(b) { AN::App(f, y) if o.n(y) == AN::Var(v) => x = f, _ => break } } x }; matches!(spine(o, a).1[..], [.., l, r] if eta(l.2) == eta(r.2)) };
    let short = go(o, s.result, true, &mut seen);
    if s.kind != "thm" || !idle(o, short) { s.result = short }
    match &mut s.body {
        Body::Term(t) => *t = go(o, *t, false, &mut seen),
        Body::Record(fs) => for f in fs { f.2 = go(o, f.2, true, &mut seen) },
        Body::Data { ctors, .. } => for c in ctors { c.1 = go(o, c.1, true, &mut seen) },
        _ => {}
    }
}

/// The explicit places for a category: the place, those of its two levels, and the place of its objects.
pub fn categories(name: &str) -> Vec<(usize, usize, usize, usize)> { tele(name).map_or(vec![], |t| t.cats.clone()) }

struct Elide<'a> {
    o: &'a mut Out,
    teles: Map<Sym, Option<Arc<Tele>>>, heads: Map<V, Option<Arc<str>>>, cands: Set<V>,
    done: Map<(A, bool), A>, weak: Map<A, bool>, lacking: Map<A, u64>, found: Map<A, Option<Arc<Vec<String>>>>, keys: Map<A, u64>, sites: Map<(u64, bool), u32>,
    inst: Set<String>,
    /// Variables that are instances behind a let, and those of them that a look-up has to find
    local: Set<V>, wanted: Set<V>, outer: Set<V>, funs: Map<V, usize>, etas: Map<A, Option<A>>, sizes: Map<A, u64>, again: Set<V>, fields: Set<V>,
    /// Fields of variables that can be instances behind a let, and those that a look-up has to find
    often: Map<A, bool>, leaves: Map<A, Option<V>>, scope: Vec<V>, written: u32, /** a constructor's type, which takes no let */ flat: bool, floor: usize, unwrapped: bool, /** every term tells its own type, so that it can be shared */ alone: bool, bringing: Vec<A>, frees: std::cell::RefCell<Map<A, Arc<Vec<V>>>>,
    /// What the line and the unfolds around open.
    lined: Vec<String>,
    open: Set<String>, stopped: Set<Arc<str>>, under: Map<Sym, Arc<Masks>>, through: Map<Arc<str>, u64>,
    /** nothing implicit is written */ bold: bool, proof: bool,
}
#[derive(Clone, Copy, PartialEq)]
enum Do { Omit, /** an instance that the types tell */ Blank, Check, Infer, /** inferred, but for the levels at its head */ Pinned, /** a λ whose body tells, and whose binders are typed by these arguments */ Lam(bool, bool) }
struct Plan { args: Vec<Do>, places: Vec<usize>, levels: bool, /** the levels that nothing shows */ lacks: u64, outside: bool, /** written x.label, x being this argument */ field: Option<usize> }
/// An explicit form of an instance of the base.
fn alias(g: &str) -> Option<(&'static str, &'static [usize])> {
    Some(match g { "Π_coded'" => ("Π_coded", &[2, 3]), "Σ_coded'" => ("Σ_coded", &[2, 3]), "El-coded'" => ("El-coded", &[]), "Prod-coded" => ("Σ_coded", &[1, 3]), _ => return None })
}
impl Elide<'_> {
    fn tele(&mut self, g: Sym) -> Option<Arc<Tele>> { let o = &*self.o; self.teles.entry(g).or_insert_with(|| tele(o.text(g))).clone() }
    fn key(&mut self, a: A) -> u64 {
        if let Some(&k) = self.keys.get(&a) { return k }
        let n = self.o.n(a);
        let mut h = 0xcbf29ce484222325u64;
        let mut mix = |x: u64| h = (h.rotate_left(7) ^ x).wrapping_mul(0x9e3779b97f4a7c15);
        let text = |s: &str| s.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        match n {
            AN::Var(v) => mix(if self.outer.contains(&v) { text(self.o.text(self.o.vars[v as usize].hint)) } else { 7 }),
            AN::Global(a, b) => { mix(text(self.o.text(a))); mix(text(self.o.text(b))) }
            AN::Named(_, _, s, _) | AN::Proj(_, s) | AN::Univ(s) | AN::Raw(s, _) => mix(text(self.o.text(s))),
            AN::Nat(k) => mix(text(&self.o.nats[k as usize].to_string())),
            AN::Lam(..) => mix(1), AN::Pi(..) => mix(2), AN::Sigma(..) => mix(3), AN::Let(..) => mix(4), AN::Tuple(_) => mix(5),
            _ => mix(6),
        }
        let mut xs = vec![];
        self.o.parts(n, |x| if x != NONE { xs.push(x) });
        for x in xs { let k = self.key(x); h = (h.rotate_left(7) ^ k).wrapping_mul(0x9e3779b97f4a7c15) }
        let k = h >> 16;
        self.keys.insert(a, k);
        k
    }
    fn site(&mut self, exact: A, x: A, outside: bool) -> A {
        let k = self.key(exact);
        let o = &mut *self.o;
        let i = *self.sites.entry((k, outside)).or_insert_with(|| { o.sites.push((k, outside)); o.sites.len() as u32 - 1 });
        self.o.mk(AN::Site(i, x))
    }
    /// The name at the head of a term's type.
    fn head_of(&mut self, a: A) -> Option<Arc<str>> {
        let h = spine(self.o, a).0;
        match self.o.n(h) {
            AN::Var(v) => self.heads.get(&v).cloned().flatten(),
            AN::Global(g, _) => self.tele(g)?.head.clone(),
            AN::Proj(x, l) => { let t = tele(&self.head_of(x)?)?; let l = self.o.text(l); t.fields.iter().find(|f| f.0 == l)?.1.clone() }
            AN::Ann(t, _) => type_head(self.o, t),
            _ => None,
        }
    }
    /// The instances from which a look-up makes the term again.
    fn found(&mut self, a: A) -> Option<Arc<Vec<String>>> {
        if let AN::Raw(s, l) = self.o.n(a) { if matches!(self.o.text(s), "i$" | "i $") { let x = self.o.lists[l as usize][0]; return self.find(x).map(Arc::new) } }
        if let Some(r) = self.found.get(&a) { return r.clone() }
        let r = self.find(a).or_else(|| self.leaf(a)).map(Arc::new);
        self.found.insert(a, r.clone());
        r
    }
    /// A term that stands often as an instance, and that no look-up finds, is bound once.
    fn leaf(&mut self, a: A) -> Option<Vec<String>> {
        if self.head_of(a).as_deref() == Some("Enc") { return None }
        if self.flat { return None }
        if !*self.often.get(&a)? {
            let coded = matches!(self.o.n(a), AN::Proj(_, l) if self.o.text(l) == "coded");
            if !coded && !CLASSES.read().unwrap().contains(&*self.head_of(a)?) { return None }
        }
        // a let below a binder is a wall to sharing
        if self.alone && self.free(a).iter().any(|v| !self.outer.contains(v)) { return None }
        let mut root = a;
        while let AN::Proj(x, _) = self.o.n(root) { root = x }
        let (h, xs) = spine(self.o, root);
        if let AN::Global(g, _) = self.o.n(h) { if let Some(t) = self.tele(g) {
            // The instance of this name would stop the look-up; and a family has to show its arguments.
            if !self.stopped.is_empty() && t.instance && !crate::inst::off(self.o.text(g)) { return None }
            if (xs.len()..t.places.len()).any(|j| t.masks().res >> j & 1 == 0) { return None }
        } }
        Some(vec![format!("\u{1}{a}")])
    }
    /// A binder's type, the result or the body.
    fn root(&mut self, t: A, checked: bool) -> A {
        let (mut count, mut order, mut todo): (Map<A, u32>, Vec<A>, Vec<(A, bool)>) = (Map::default(), vec![], vec![(t, false)]);
        while let Some((a, done)) = todo.pop() {
            if done { order.push(a); continue }
            if a == NONE || count.insert(a, 0).is_some() { continue }
            todo.push((a, true));
            self.o.parts(self.o.n(a), |x| todo.push((x, false)));
        }
        count.insert(t, 1);
        if !std::mem::take(&mut self.unwrapped) { if let Some(t) = self.unwrap(t, &order) { self.unwrapped = true; return self.root(t, checked) } }
        // how often, and whether as the argument itself
        let mut seats: Map<A, (u32, bool)> = Map::default();
        for &a in order.iter().rev() {
            let (c, n) = (count[&a], self.o.n(a));
            if let AN::Named(_, Mode::Inst, _, mut x) = n {
                let mut whole = true;
                loop { let e = seats.entry(x).or_default(); *e = (e.0.saturating_add(c), e.1 || whole); whole = false; match self.o.n(x) { AN::Proj(y, _) => x = y, _ => break } }
            }
            self.o.parts(n, |x| if let Some(e) = count.get_mut(&x) { *e = e.saturating_add(c) });
        }
        let (mut often, mut all): (Map<A, bool>, Map<A, bool>) = Default::default();
        for (a, (c, whole)) in seats {
            let given = matches!(self.o.n(a), AN::Var(v) if self.outer.contains(&v) && !self.cands.contains(&v) && self.heads.contains_key(&v));
            if !given && !matches!(self.o.n(a), AN::Proj(..) | AN::App(..) | AN::Named(..) | AN::Global(..)) || !self.o.inferable(a) || self.size(a) > 3000 { continue }
            let free = self.free(a);
            if !free.iter().all(|v| !self.again.contains(v) || !self.outer.contains(v)) { continue }
            if c > 1 && (c as u64 - 1) * (self.size(a) + 12) >= 24 { often.insert(a, whole); }
            all.insert(a, whole);
        }
        let both = order.len() < 20_000 && all.len() > often.len();
        let (inst, wanted) = if both { (self.inst.clone(), self.wanted.clone()) } else { Default::default() };
        self.written = 0;
        let r = self.with(often, t, checked);
        if !both || self.written == 0 { return r }
        // Binding what stands once may free the text above it.
        let (inst, wanted) = (std::mem::replace(&mut self.inst, inst), std::mem::replace(&mut self.wanted, wanted));
        let s = self.with(all, t, checked);
        if self.size(s) < self.size(r) { return s }
        (self.inst, self.wanted) = (inst, wanted);
        r
    }
    /// e under unfold … in: nothing is bound outside.
    fn unfolded(&mut self, mut line: Vec<String>, e: A) -> A {
        use std::mem::{replace, take};
        line.extend(self.open.iter().cloned());
        let ((open, stopped), floor) = (opened(&line), self.scope.len());
        let was = (replace(&mut self.open, open), replace(&mut self.stopped, stopped), take(&mut self.under), take(&mut self.through), take(&mut self.done), take(&mut self.weak), take(&mut self.found));
        let more = (take(&mut self.leaves), replace(&mut self.floor, floor));
        let e = self.go(e, true);
        let e = self.bring(None, e);
        (self.open, self.stopped, self.under, self.through, self.done, self.weak, self.found) = was;
        (self.leaves, self.floor) = more;
        e
    }
    /// t without the optional types of what stands once.
    fn unwrap(&mut self, t: A, order: &[A]) -> Option<A> {
        if !order.iter().any(|&a| self.o.is_optional(a)) { return None }
        let mut count: Map<A, u32> = order.iter().map(|&a| (a, 0)).collect();
