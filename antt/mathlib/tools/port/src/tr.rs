// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The translation of terms: val, ty and code for data, check and infer for proofs.
use crate::env::*;
use crate::fail;
use crate::inst::Site;
use crate::kernel::T;
use crate::level::{self, ItemId, Use};
use crate::base::{field_label, item_name};
use crate::out::*;
use crate::sig::*;
use crate::stated::Has;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::Arc;

pub const DATA: u32 = 0;
pub const UNBUNDLED: u32 = 1;
pub fn proof_tag(s: Sh) -> u32 { s + 2 }

#[derive(Clone, Default)]
pub struct Known { pub eq: Name, pub and: Name, pub iff: Name, pub or: Name, pub not: Name, pub exists: Name, pub tru: Name, pub fals: Name,
    pub ne: Name, pub ge: Name, pub gt: Name, pub id: Name, pub nat: Name, pub refl: Name, pub rfl: Name, pub and_intro: Name, pub iff_intro: Name, pub let_fun: Name, pub ndrec: Name }
/// A stated type is left out if it is so few unfoldings away from the type that antt will meet.
const NEAR: usize = 8;
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Want { Val, Ty, Code }

/// What one declaration's translation keeps.
#[derive(Default)]
pub struct State {
    pub o: Out,
    pub vars: Map<(E, bool), V>,
    pub hints: Map<E, Name>,
    pub data: Map<(E, Want, bool), (A, T)>,
    pub inferred: Map<E, (A, Sh, E, T)>,
    checked: Map<(E, E, Sh), (A, T)>,
    forms: Map<(E, Sh, bool), (A, T)>,
    projected: Map<(E, E, u32, bool), ((A, E, Option<Sh>), T)>,
    pub in_proof: bool,
    /// In the body of a sealed definition, which has an unfolding line.
    pub shut_body: bool,
    /// What the statements of hoisted proofs need.
    pub sig_extra: Vec<T>,
    pub hoisted: Map<(A, E), A>,
    /// The parts of items that the text names.
    pub used: Set<(ItemId, &'static str)>,
    /// Slots made on the way.
    pub aux: Vec<Slot>,
    /// Lemmas for proofs of classes.
    pub found: Vec<Slot>,
    pub item: ItemId,
    pub paths: crate::paths::Memo,
    pub dims: Map<u32, V>,
    pub split: crate::split::Split,
    pub calls: crate::wrap::Calls,
    /// The variable of λ x _ _. x
    pub any: Option<V>,
    pub types: crate::stated::Types,
    pub dec: crate::dec::Dec,
    /// The decompiled proofs, by slot.
    pub rterms: Map<String, A>,
    /// What they unfold.
    pub rlines: Map<String, Vec<String>>,
    /// Other decompiled proofs with their lines: the shortest text is taken.
    pub ralts: Map<String, Vec<(A, Vec<String>)>>,
    pub sites: crate::inst::Sites,
    pub rec: crate::rec::Memo,
    other: Option<Box<State>>,
}
impl State {
    /// What is kept of translated terms changes place with another set.
    pub fn swap_memo(&mut self) {
        let mut o = self.other.take().unwrap_or_default();
        std::mem::swap(&mut self.data, &mut o.data); std::mem::swap(&mut self.forms, &mut o.forms); std::mem::swap(&mut self.projected, &mut o.projected);
        std::mem::swap(&mut self.inferred, &mut o.inferred); std::mem::swap(&mut self.checked, &mut o.checked); std::mem::swap(&mut self.paths, &mut o.paths);
        self.other = Some(o);
    }
    /// Drops the lemmas from the k-th on, and all that is kept of terms that name them.
    pub fn give_up(&mut self, k: usize) {
        if self.aux.len() <= k { return }
        let names: Vec<String> = self.aux.drain(k..).map(|s| s.name).collect();
        let gone = self.o.retire(&names);
        let keep = |a: A| a == NONE || !gone[a as usize];
        self.hoisted.retain(|_, h| keep(*h));
        self.dec.elim.later.retain(|x| !names.contains(&x.0));
        self.split.steps.retain(|_, x| keep(x.0)); self.split.closed.retain(|_, x| keep(x.0));
        for _ in 0..2 {
            self.data.retain(|_, x| keep(x.0)); self.forms.retain(|_, x| keep(x.0)); self.projected.retain(|_, x| keep(x.0.0));
            self.inferred.retain(|_, x| keep(x.0)); self.checked.retain(|_, x| keep(x.0)); self.paths.retain(keep);
            self.swap_memo();
        }
    }
    /// Before a second translation of data.
    pub fn forget_data(&mut self) { self.data.retain(|k, _| k.2); self.forms.retain(|k, _| k.2); self.projected.retain(|k, _| k.3) }
    /// Before a second translation of a proof.
    pub fn forget_proofs(&mut self) {
        self.data.retain(|k, _| !k.2); self.forms.retain(|k, _| !k.2); self.projected.retain(|k, _| !k.3);
        self.inferred.clear(); self.checked.clear(); self.split.steps.clear(); self.split.closed.clear(); self.paths.forget();
    }
}
pub struct Tr {
    pub cx: Cx,
    pub l: State,
    pub shapes: Shapes,
    pub known: Known,
    pub uses: Map<(Name, Ls), (Use, Arc<Sig>)>,
    sorts: Map<(Name, Ls), Option<L>>,
    pub congrs: Map<Name, Option<std::rc::Rc<crate::lines::Congr>>>,
    pub may_form: Map<(Name, Ls), Vec<(usize, usize)>>,
    pub formed: Map<(Name, Ls, Vec<(usize, Sh)>), Arc<Sig>>,
    /// In the second pass: the definitions that unfold everywhere.
    pub open: Option<&'static Set<ItemId>>,
}

impl Tr {
    pub fn new() -> Tr {
        let f = |s: &str| find(s).unwrap_or(u32::MAX);
        Tr { cx: Cx::default(), l: State::default(), shapes: Shapes::default(), uses: Map::default(), sorts: Map::default(), congrs: Map::default(), may_form: Map::default(), formed: Map::default(), open: None,
            known: Known { eq: f("Eq"), and: f("And"), iff: f("Iff"), or: f("Or"), not: f("Not"), exists: f("Exists"), tru: f("True"), fals: f("False"),
                ne: f("Ne"), ge: f("GE.ge"), gt: f("GT.gt"), id: f("id"), nat: f("Nat"), refl: f("Eq.refl"), rfl: f("rfl"), and_intro: f("And.intro"), iff_intro: f("Iff.intro"), let_fun: f("letFun"), ndrec: f("Eq.ndrec") } }
    }
    /// Runs f on the thread's second Tr: what all threads share is computed there, so that the first goes the same way whoever computes it.
    pub fn aside<R>(&mut self, f: impl FnOnce(&mut Tr) -> R) -> Result<R, Fail> {
        if self.cx.side { return self.apart(f) }
        thread_local!(static SIDE: std::cell::Cell<Option<Box<Tr>>> = Default::default());
        let mut t = SIDE.take().filter(|t| t.cx.nodes.len() < 8_000_000).unwrap_or_else(|| Box::new(Tr::new()));
        t.cx.side = true;
        (t.cx.k.limit, t.cx.k.minimize) = (self.cx.k.limit, self.cx.k.minimize);
        let r = t.apart(f);
        SIDE.set(Some(t));
        r
    }
    /// Runs f with a declaration's state of its own.
    pub fn apart<R>(&mut self, f: impl FnOnce(&mut Tr) -> R) -> Result<R, Fail> {
        let saved = std::mem::take(&mut self.l);
        let (trail, steps) = (std::mem::take(&mut self.cx.k.trail), std::mem::take(&mut self.cx.k.steps));
        let flags = (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs);
        let r = attempt(|| f(self));
        (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs) = flags;
        self.l = saved;
        (self.cx.k.trail, self.cx.k.steps) = (trail, steps);
        r
    }
    pub fn name(&mut self, item: ItemId, part: &'static str) -> String { self.l.used.insert((item, part)); item_name(item, part) }
    pub fn global(&mut self, u: &Use, part: &'static str) -> A {
        let (n, k) = (self.name(u.item, part), if part == "main" { 0 } else { level::plain(level::item_mask(u.item).0).len() });
        let ls: Vec<&str> = u.alevels.split(", ").collect();
        self.l.o.global(&n, &ls[..ls.len() - k].join(", "))
    }
    pub fn base(&mut self, name: &str, levels: &str, xs: &[A]) -> A {
        if self.l.dec.on { if let Some(r) = crate::dec_elim::short(self, name, levels, xs) { return r } }
        if let Some(h) = HEADS.iter().find(|h| h.0 == name).filter(|_| self.l.in_proof && self.cheap()) {
            if h.2.is_empty() { return self.l.o.call(h.1, levels, xs) }
            let f = self.l.o.global(h.1, levels);
            let f = self.l.o.named(f, Mode::Implicit, h.2, xs[0]);
            return self.l.o.apps(f, &xs[1..]);
        }
        self.short(name, levels, xs).unwrap_or_else(|| self.l.o.call(name, levels, xs))
    }

    // Variables
    pub fn v(&mut self, x: E, code: bool) -> V {
        if let Some(&v) = self.l.vars.get(&(x, code)) { return v }
        let h = self.l.hints.get(&x).map_or("x", |&n| show(n));
        let h = if h.is_empty() || h.starts_with('_') || h == "[anonymous]" { if self.cx.tag(x) > 1 { "h" } else { "x" } } else { h };
        let v = self.l.o.new_var(&if code { crate::names::code_of(h) } else { h.to_string() }, self.cx.level(x) * 2 + code as u32);
        self.l.vars.insert((x, code), v);
        v
    }
    pub fn var(&mut self, x: E, code: bool) -> A { let v = self.v(x, code); self.l.o.var(v) }
    /// A local for the binder of node b, above the terms es.
    pub fn fresh(&mut self, b: E, ty: E, tag: u32, es: &[E]) -> E {
        let l = self.cx.above(es).max(self.cx.level(ty) + 1);
        self.named_local(b, l, ty, tag)
    }
    /// Binders of different names have different variables.
    fn named_local(&mut self, b: E, l: u32, ty: E, tag: u32) -> E {
        let n = self.cx.binder_name(b);
        let more = match n { Some(n) if tag != UNBUNDLED => show(n).bytes().take_while(|&b| b != b'.').fold(0u32, |h, b| h.wrapping_mul(31).wrapping_add(b as u32)) % 4093 + 1 << 20, _ => 0 };
        let x = self.cx.local(l, ty, tag | more);
        if let Some(n) = n { self.l.hints.entry(x).or_insert(n); }
        x
    }
    /// As fresh, and above the variables of t.
    pub fn fresh_over(&mut self, b: E, ty: E, tag: u32, es: &[E], t: A) -> E {
        let l = self.cx.above(es).max(self.cx.level(ty) + 1).max(self.l.o.depth(t) / 2 + 1);
        self.named_local(b, l, ty, tag)
    }
    /// The tag of a first-class variable of this type.
    pub fn first_tag(&mut self, ty: E) -> u32 { if self.cx.is_prop(ty) { proof_tag(EL) } else { DATA } }

    // Levels
    /// The level of ty t.
    pub fn alev(&mut self, t: E) -> String {
        let l = self.cx.sort_of(t);
        if self.cx.is_zero(l) { "0".into() } else { level::alevel(&mut self.cx, l) }
    }
    /// The level of form_ty s p.
    pub fn form_lev(&mut self, s: Sh, p: E) -> String { match self.form_sort(s, p) { None => "0".into(), Some(l) => level::alevel(&mut self.cx, l) } }
    /// The Sort of form_ty s p, if something of data stands in it.
    pub fn form_sort(&mut self, s: Sh, p: E) -> Option<L> {
        fn go(t: &mut Tr, s: Sh, p: E, acc: &mut Vec<L>) {
            let s = t.shape(s);
            if s == Shape::Rec { acc.extend(t.record_sort(p)); return }
            if s == Shape::Var { let l = t.plain_sort(t.cx.head(p)); acc.push(l); return }
            if matches!(s, Shape::El | Shape::True | Shape::False) { return }
            let p = t.view(p);
            let xs = t.cx.spine(p).1;
            let data = |t: &mut Tr, a: E, acc: &mut Vec<L>| { let l = t.cx.sort_of(a); if !t.cx.is_zero(l) { acc.push(l) } };
            match s {
                Shape::Pi(d, c) => {
                    let Pi(a, b) = t.cx.n(p) else { unreachable!() };
                    match d { Some(d) => go(t, d, a, acc), None => data(t, a, acc) }
                    let x = t.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
                    let b = t.cx.inst(b, &[x]);
                    go(t, c, b, acc)
                }
                Shape::Path => data(t, xs[0], acc),
                Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => { go(t, a, xs[0], acc); go(t, b, xs[1], acc) }
                Shape::Not(a) => go(t, a, xs[0], acc),
                Shape::Ex(b) => { data(t, xs[0], acc); let (_, q) = t.ex_body(&xs); go(t, b, q, acc) }
                _ => {}
            }
        }
        let mut acc = vec![];
        go(self, s, p, &mut acc);
        acc.into_iter().reduce(|a, b| self.cx.lmk(LN::Max(a, b)))
    }
    /// The Sort of the record of a structure of proofs, if it is above Type 0.
    pub fn record_sort(&mut self, p: E) -> Option<L> {
        let p = self.unalias(p);
        let Const(c, ls) = self.cx.n(self.cx.head(p)) else { return None };
        let Kind::Ind(i) = &decl(c).kind else { return None };
        if !i.structure_like() || !crate::base::all(c).is_empty() { return None }
        if let Some(&r) = self.sorts.get(&(c, ls)) { return r }
        let t = self.cx.const_type(i.ctors[0], ls);
        let xs = self.cx.open_pis(t, 1, usize::MAX).0;
        let mut r = None;
        if xs[i.params..].iter().all(|&x| { let a = self.cx.local_type(x); self.cx.is_prop(a) }) {
            for &x in &xs[i.params..] {
                let a = self.cx.local_type(x);
                let s = self.strict_shape(a);
                if let Some(l) = self.form_sort(s, a) { r = Some(r.map_or(l, |k| self.cx.lmk(LN::Max(k, l)))) }
            }
        }
        self.sorts.insert((c, ls), r);
        r
    }
    pub fn ex_body(&mut self, xs: &[E]) -> (E, E) {
        let tag = self.first_tag(xs[0]);
        let x = self.fresh(xs[1], xs[0], tag, xs);
        (x, self.cx.beta(xs[1], &[x]))
    }

    // Obligations
    /// A term of the type 'from' stands where 'to' is wanted. For a proof both are read as El.
    pub fn conv(&mut self, term: A, from: E, to: E, proof: bool) -> A {
        if from == to { return term }
        let m = self.cx.mark();
        if !self.cx.defeq(from, to) { fail!("conv", "{} ≟ {}", self.cx.show(from, 4), self.cx.show(to, 4)) }
        let t = self.cx.take(m);
        if self.cx.is_hard(t) {
            if proof && self.l.dec.on && !self.l.dec.sure { if let Some(r) = self.cast_by_rfl(term, from, to) { return r } }
            return crate::paths::cast(self, term, from, to, proof, t)
        }
        if proof { if let Some(r) = self.opened(term, t) { return r } }
        self.cx.push(t);
        if proof && self.l.in_proof && self.counts(t, from, to) { if let Some(r) = crate::paths::over_numerals(self, term, from, to) { return r } }
        term
    }
    /// Equal with no hard step; the trace is pushed if so.
    pub fn soft(&mut self, a: E, b: E) -> bool {
        if a == b { return true }
        let m = self.cx.mark();
        if !self.cx.defeq(a, b) { return false }
        let t = self.cx.take(m);
        if self.cx.is_hard(t) { return false }
        self.cx.push(t);
        true
    }
    /// f : t, as a function.
    pub fn as_pi(&mut self, f: A, t: E, proof: bool) -> (A, E, E) {
        if let Pi(a, b) = self.cx.n(t) { return (f, a, b) }
        let m = self.cx.mark();
        let (a, b) = self.cx.ensure_pi(t);
        let tr = self.cx.take(m);
        if self.cx.is_hard(tr) {
            let (g, w) = crate::paths::cast_whnf(self, f, t, proof);
            let Pi(a, b) = self.cx.n(w) else { fail!("paths", "no function: {}", self.cx.show(w, 3)) };
            return (g, a, b);
        }
        if proof { if let Some(r) = self.opened(f, tr) { return (r, a, b) } }
        self.cx.push(tr);
        (f, a, b)
    }
    pub fn as_whnf(&mut self, x: A, t: E, proof: bool) -> (A, E) {
        let m = self.cx.mark();
        let w = self.cx.whnf(t);
        let tr = self.cx.take(m);
        if self.cx.is_hard(tr) { return crate::paths::cast_whnf(self, x, t, proof) }
        self.cx.push(tr);
        (x, w)
    }

    // Data
    pub fn val(&mut self, e: E) -> A { self.data(e, Want::Val) }
    pub fn has_val(&self, e: E) -> bool { self.l.data.contains_key(&(e, Want::Val, self.l.in_proof)) }
    /// The AnTT type of the elements of t.
    pub fn ty(&mut self, t: E) -> A { self.data(t, Want::Ty) }
    pub fn code(&mut self, t: E) -> A { self.data(t, Want::Code) }
    fn data(&mut self, e: E, want: Want) -> A {
        let key = (e, want, self.l.in_proof);
        if let Some(&(a, t)) = self.l.data.get(&key) { self.cx.push(t); return a }
        deep();
        let (m, _in) = (self.cx.mark(), crate::dec_arith::InData::enter());
        let a = self.data_new(e, want);
        let t = self.cx.take(m);
        self.cx.push(t);
        self.has_own(a, match want { Want::Val => Has::TypeOf(e), Want::Ty => Has::Universe(e), Want::Code => Has::Code(e) }, t);
        self.l.data.insert(key, (a, t));
        a
    }
    fn bundle(&mut self, t: E) -> A {
        let (l, a, c) = (self.alev(t), self.ty(t), self.code(t));
        if !self.cheap() || !self.l.in_proof { return self.base("U-mk", &l, &[a, c]) }
        let o = &mut self.l.o;
        let (ls, u) = ([o.sym("carrier"), o.sym("coded")], o.global("U", &l));
        let (ls, xs) = (o.list(&ls), o.list(&[a, c]));
        let r = o.mk(AN::Record(ls, xs));
        o.optional(u, r)
    }
    /// From a term of U.
    pub fn unbundle(&mut self, a: A, want: Want) -> A {
        match want { Want::Val => a, Want::Ty => self.l.o.proj(a, "carrier"), Want::Code => self.l.o.proj(a, "coded") }
    }
    fn data_new(&mut self, e: E, want: Want) -> A {
        if want != Want::Val {
            let s = self.cx.infer(e);
            let l = self.cx.ensure_sort(s);
            if self.cx.is_zero(l) {
                let c = self.val(e);
                return self.base(if want == Want::Ty { "El" } else { "El-coded'" }, "", &[c]);
            }
        }
        match self.cx.n(e) {
            Sort(l) => {
                if want == Want::Val { return self.bundle(e) }
                let ty = want == Want::Ty;
                if self.cx.is_zero(l) { self.base(if ty { "Ω" } else { "Ω-coded" }, "", &[]) }
                else { let l = level::alevel(&mut self.cx, l); self.base(if ty { "U" } else { "U-coded" }, &l, &[]) }
            }
            Pi(a, b) => {
                let prop = self.cx.is_prop(e);
                if want == Want::Val && !prop { return self.bundle(e) }
                let tag = self.first_tag(a);
                let x = self.fresh(e, a, tag, &[e]);
                let b = self.cx.inst(b, &[x]);
                let (v, ta) = (self.v(x, false), self.ty(a));
                if prop {
                    let m = self.cx.infer(b);
                    self.cx.ensure_sort(m);
                    let (l, c) = (self.alev(a), self.val(b));
                    let c = self.lam(v, c);
                    return self.base("Allᵖ", &l, &[ta, c]);
                }
                let tb = self.ty(b);
                if want == Want::Ty { return self.l.o.mk(AN::Pi(Mode::Explicit, v, ta, tb)) }
                let (l, ca, cb) = (format!("{}, {}", self.alev(a), self.alev(b)), self.code(a), self.code(b));
                let (tb, cb) = (self.l.o.lam(v, tb), self.l.o.lam(v, cb));
                self.base("Π_coded'", &l, &[ta, tb, ca, cb])
            }
            Lam(a, b) => {
                let tag = self.first_tag(a);
                let x = self.fresh(e, a, tag, &[e]);
                let b = self.cx.inst(b, &[x]);
                let (v, b) = (self.v(x, false), self.val(b));
                self.lam(v, b)
            }
            Let(_, v, b) => { if let Some(r) = crate::rec::binding(self, e, want) { return r } let b = self.cx.inst(b, &[v]); self.data(b, want) }
            Nat(n) => { let n = self.cx.nats[n as usize].clone(); self.l.o.nat(n) }
            Str(s) => { let s = self.cx.strs[s as usize].clone(); let e = self.spell(&s); self.val(e) }
            Var(_) => unreachable!(),
            _ => self.apply(e, want),
        }
    }
    fn spell(&mut self, s: &str) -> E {
        let (ch, z) = (self.cx.call("Char", &[], &[]), self.cx.lzero());
        let mut l = self.cx.call("List.nil", &[z], &[ch]);
        for c in s.chars().rev() {
            let n = self.cx.nat(crate::big::Big::of(c as u32));
            let c = self.cx.call("Char.ofNat", &[], &[n]);
            l = self.cx.call("List.cons", &[z], &[ch, c, l])
        }
        self.cx.call("String.ofList", &[], &[l])
    }
    /// e, η-expanded until its head has k more arguments.
    pub fn eta(&mut self, e: E, k: usize) -> E {
        let t = self.cx.infer(e);
        let l = self.cx.above(&[e, t]);
        let (mut xs, mut t, mut names) = (vec![], t, vec![]);
        for i in 0..k {
            let w = if let Pi(..) = self.cx.n(t) { t } else { let (a, b) = self.cx.ensure_pi(t); self.cx.mk(Pi(a, b)) };
            let Pi(a, b) = self.cx.n(w) else { unreachable!() };
            names.push(self.cx.binder.get(&w).copied());
            let x = self.cx.local(l + i as u32, a, 0);
            xs.push(x);
            t = self.cx.inst(b, &[x]);
        }
        let b = self.cx.beta(e, &xs);
        let r = self.cx.bind(Lam, &xs, b);
        let mut y = r;
        for n in names { if let Some(n) = n { self.cx.binder.entry(y).or_insert(n); } let Lam(_, b) = self.cx.n(y) else { break }; y = b }
        r
    }
    /// A datum as an argument.
    pub fn data_arg(&mut self, a: E, dom: E) -> A {
        let t = self.cx.infer(a);
        let (m, v) = (self.cx.mark(), self.val(a));
        let r = self.conv(v, t, dom, false);
        let t = self.cx.squash(m);
        self.has(r, Has::Type(dom), t, 1);
        r
    }
    /// An argument of a first-class function.
    pub fn first_arg(&mut self, a: E, dom: E) -> A { if self.cx.is_prop(dom) { self.proof_arg(a, dom, EL) } else { self.data_arg(a, dom) } }
    /// A proof as an argument, in data or in a proof.
    pub fn proof_arg(&mut self, a: E, p: E, s: Sh) -> A {
        if self.l.in_proof { return self.check(a, p, s) }
        if let Some(b) = crate::rec::found_again(self, a) {
            let (m, mode) = (self.cx.mark(), self.cx.k.mode);
            let frozen = std::mem::replace(&mut self.l.sites.frozen, true);
            let r = attempt(|| self.proof_arg(b, p, s));
            self.l.sites.frozen = frozen;
            match r { Ok(r) => return r, Err(_) => { self.cx.drop_to(m); (self.l.in_proof, self.cx.k.mode) = (false, mode) } }
        }
        let b = crate::rec::contract(&mut self.cx, a); if b != a { if let Some(l) = self.l.rec.label.get(&a).cloned() { self.l.rec.label.insert(b, l); } if self.l.rec.laws.contains(&a) { self.l.rec.laws.insert(b); } return self.proof_arg(b, p, s) }
        let a = if crate::kernel::boxes() { crate::seal::inside(&mut self.cx, u32::MAX, a, p) } else { a };
        let m = self.cx.mark();
        self.l.in_proof = true;
        let r = { let _d = crate::cases::Dearly::of(self.l.item); self.check(a, p, s) };
        self.l.in_proof = false;
        let t = self.cx.take(m);
        if t != 0 && !self.l.hoisted.contains_key(&(r, p)) && self.cx.head_const(a).is_some_and(is_aux_proof) && self.is_hoisted(t) {
            // the lemma that is made here takes in the one that Lean made
            let b = crate::rec::whole(self, a, 20_000);
            if b != a {
                if let Some(l) = self.l.rec.label.get(&a).cloned() { self.l.rec.label.insert(b, l); } if self.l.rec.laws.contains(&a) { self.l.rec.laws.insert(b); }
                let (m, mode) = (self.cx.mark(), self.cx.k.mode);
                match attempt(|| self.proof_arg(b, p, s)) { Ok(h) => return h, Err(_) => { self.cx.drop_to(m); (self.l.in_proof, self.cx.k.mode) = (false, mode) } }
            }
        }
        if t != 0 && self.is_hoisted(t) { if let Some(h) = crate::clauses::over_calls(self, a, p, s) { return h } }
        let h = if t == 0 { r } else { self.hoist(r, a, p, s, t) };
        if !matches!(self.l.o.n(h), AN::Var(_)) { self.l.rec.proofs.insert(h, (a, p, s)); if h != r { self.l.rec.hoists.insert(h); } }
        h
    }
    /// The carrier or the code of a family, as a function of its arguments.
    pub fn family_arg(&mut self, a: E, dom: E, arity: u32, want: Want) -> A {
        if arity == 0 { return self.data(a, want) }
        if matches!(self.cx.n(a), Local(_, t, UNBUNDLED) if self.family(t).is_some_and(|f| f.0 == arity)) && !self.is_plain(a) { return self.var(a, want == Want::Code) }
        let (mut t, mut xs, mut b) = (dom, vec![], a);
        for _ in 0..arity {
            let Pi(d, r) = self.cx.n(t) else { unreachable!() };
            // the binder's own type, where there is one, spares comparisons
            let (named, d) = if let Lam(d2, _) = self.cx.n(b) { (b, d2) } else { (t, d) };
            let tag = self.first_tag(d);
            let x = self.fresh(named, d, tag, &[a, dom, *xs.last().unwrap_or(&a)]);
            xs.push(x);
            t = self.cx.inst(r, &[x]);
            b = self.cx.beta(b, &[x]);
        }
        let r = self.data(b, want);
        let vs: Vec<V> = xs.iter().map(|&x| self.v(x, false)).collect();
        vs.iter().rev().fold(r, |r, &v| self.lam(v, r))
    }
    /// The family of the forms of the predicate a in the shape s, or that they are propositions.
    fn form_arg(&mut self, a: E, dom: E, arity: u32, s: Sh, mere: bool) -> A {
        let (xs, b) = crate::dec_elim::open_family(self, a, dom, arity as usize, &[dom]);
        let r = if mere { let (h, l) = (self.is_prop_form(s, b), self.l.o.sym("prop")); let (l, h) = (self.l.o.list(&[l]), self.l.o.list(&[h])); self.l.o.mk(AN::Record(l, h)) } else { self.form_ty(s, b) };
        let vs: Vec<V> = xs.iter().map(|&x| self.v(x, false)).collect();
        self.l.o.lams(&vs, r)
    }
    /// That El of the predicate a is a family of propositions.
    pub fn mere_arg(&mut self, a: E, dom: E, arity: u32) -> A {
        let (xs, b) = crate::dec_elim::open_family(self, a, dom, arity as usize, &[dom]);
        let (c, vs) = (self.val(b), xs.iter().map(|&x| self.v(x, false)).collect::<Vec<_>>());
        let r = self.at("El-mere", "", &[("{p", c)]);
        self.l.o.lams(&vs, r)
    }
    /// A parameter that is a type (or its Mere) at its arguments.
    pub fn plain_at(&mut self, p: E, code: bool) -> A { let (h, xs) = self.cx.spine(p); let (f, t) = (self.var(h, code), self.cx.local_type(h)); self.first_apply(f, t, &xs) }
    /// The head at the arguments of its telescope, and the type of what is left. coded: explicit parameters become implicit (a code instance).
    pub fn telescope(&mut self, mut f: A, mut t: E, sig: &Sig, takes: &[bool], args: &[E], coded: bool) -> (A, E) {
        let n = args.len().min(sig.params.len());
        let named = (0..n).rposition(|i| coded || sig.params[i].mode != Mode::Explicit || takes[i]).map_or(NONE as usize, |i| i + 1);
        for (i, p) in sig.params[..n].iter().enumerate() {
            if i == named { self.has(f, Has::Rest(t), 0, 0) }
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let (dom, a) = (self.cx.inst(d, &args[..i]), args[i]);
            t = b;
            let (mut mode, mut name, mut code) = (sig.mode(p, coded), &p.name, (p.code_mode, &p.code));
            if let (true, Some(c)) = (coded, &p.coded) { (mode, name) = (c.0, &c.1); if let Some(k) = &c.2 { code = (k.0, &k.1) } }
            let x = match p.kind {
                PK::Data => self.data_arg(a, dom),
                PK::Proof(s) => { if !self.l.in_proof && p.name.chars().count() > 2 { self.l.rec.label.entry(a).or_insert_with(|| p.name.clone()); } self.proof_arg(a, dom, s) }
                PK::Type { arity, .. } => {
                    let form = sig.forms.iter().find(|f| f.0 == i).map(|f| f.1);
                    let (u, x) = (self.cx.infer(a), match form { Some(s) => self.form_arg(a, dom, arity, s, false), None => self.family_arg(a, dom, arity, Want::Ty) });
                    self.conv(x, u, dom, false)
                }
            };
            if mode == Mode::Inst { self.l.sites.args.entry(x).or_insert((a, dom, p.kind, self.l.in_proof)); }
            f = self.l.o.named(f, mode, name, x);
            if let (PK::Type { arity, .. }, true) = (p.kind, takes[i]) {
                let c = if let Some(f) = sig.forms.iter().find(|f| f.0 == i) { self.form_arg(a, dom, arity, f.1, true) } else if p.plain { self.mere_arg(a, dom, arity) } else { self.family_arg(a, dom, arity, Want::Code) };
                f = self.l.o.named(f, code.0, code.1, c);
            }
        }
        (f, self.cx.inst(t, &args[..n]))
    }
    pub fn first_apply(&mut self, mut f: A, mut t: E, args: &[E]) -> A {
        for &a in args {
            let (g, d, b) = self.as_pi(f, t, false);
            let x = self.first_arg(a, d);
            f = self.l.o.app(g, x);
            t = self.cx.inst(b, &[a]);
        }
        f
    }
    /// A projection function at its structure, as a projection.
    /// The structure stands at the parameters that are written.
    pub fn as_proj(&mut self, c: Name, ls: Ls, xs: &[E]) -> (A, E, Option<Sh>) {
        let p = decl(c).proj.unwrap();
        let mut t = self.cx.const_type(c, ls);
        for _ in 0..p.params { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        let Pi(d, _) = self.cx.n(t) else { unreachable!() };
        let d = self.cx.inst(d, &xs[..p.params]);
        let key = (xs[p.params], d, p.index as u32, self.l.in_proof);
        if let Some(&(r, t)) = self.l.projected.get(&key) { self.cx.push(t); return r }
        let m = self.cx.mark();
        let r = self.project(p.index as u32, xs[p.params], Some(d));
        let t = self.cx.take(m);
        self.cx.push(t);
        self.has_own(r.0, match r.2 { Some(s) => Has::Form(s, r.1), None => Has::Type(r.1) }, t);
        self.l.projected.insert(key, (r, t));
        r
    }
    /// Field i of x: the term, its Lean type, and its shape if it is a proof.
    pub fn project(&mut self, i: u32, x: E, at: Option<E>) -> (A, E, Option<Sh>) {
        let mut t = self.cx.infer(x);
        if self.cx.is_prop(t) { return self.project_proof(i, x, at) }
        let mut v = self.val(x);
        if let Some(d) = at { v = self.conv(v, t, d, false); t = d }
        if matches!(self.cx.n(x), Nat(_)) { let u = self.ty(t); v = self.l.o.mk(AN::Ann(u, v)) }
        let (v, w) = self.as_whnf(v, t, false);
        self.field(v, w, i, x)
    }
    fn field(&mut self, v: A, w: E, i: u32, x: E) -> (A, E, Option<Sh>) {
        let Const(s, ls) = self.cx.n(self.cx.head(w)) else { fail!("proj", "{}", self.cx.show(w, 3)) };
        let Kind::Ind(ind) = &decl(s).kind else { fail!("proj", "{}", self.cx.show(w, 3)) };
        let (made, sig) = self.use_sig(ind.ctors[0], ls);
        let kind = sig.params[ind.params + i as usize].kind;
        let turned = made.uniform && self.sig(made.item).params[ind.params + i as usize].kind == PK::Data;
        let (u, _) = self.use_sig(s, ls);
        let label = field_label(u.item, i as usize);
        let own = label == "0" || i == 0 && crate::base::view(u.item);
        if let (true, PK::Data, Some(p)) = (!own && crate::base::made(u.item).is_some(), kind, crate::inst::projection(s, i).filter(|&p| p != self.l.item)) {
            let ((u, sig), t, ps) = (self.use_sig(p, ls), self.cx.const_type(p, ls), self.cx.spine(w).1);
            let g = self.global(&u, "main");
            let g = self.telescope(g, t, &sig, &sig.takes, &ps, false).0;
            let q = &sig.params[ps.len()];
            return (self.l.o.named(g, q.mode, &q.name, v), self.cx.field_type(w, i, x), None);
        }
        if !own { if let Some(f) = crate::ind::made(self, w, &label, false, "") { return (self.l.o.app(f, v), self.cx.field_type(w, i, x), if let PK::Proof(h) = kind { Some(if turned { h } else { EL }) } else { None }) } }
        (crate::ind::project(self, v, w, i as usize).unwrap_or_else(|| self.l.o.proj(v, &label)), self.cx.field_type(w, i, x), if let PK::Proof(h) = kind { Some(h) } else { None })
    }
    fn project_proof(&mut self, i: u32, x: E, at: Option<E>) -> (A, E, Option<Sh>) {
        let was = std::mem::replace(&mut self.l.in_proof, true);
        let (v, s, p) = self.infer(x);
        let (v, s, p) = if self.l.dec.on && matches!(self.shape(s), Shape::El | Shape::Rec) { crate::dec_elim::unfold_at(self, v, s, p, |s| matches!(s, Shape::And(..) | Shape::Iff(..))).unwrap_or((v, s, p)) } else { (v, s, p) };
        let r = if let (Shape::And(a, b), true) = (self.shape(s), true) {
            let xs = self.cx.spine(p).1;
            (self.l.o.proj(v, if i == 0 { "0" } else { "1" }), xs[i as usize], Some(if i == 0 { a } else { b }))
        } else if let Shape::Iff(a, b) = self.shape(s) {
            let (a, b) = if i == 0 { (a, b) } else { (b, a) };
            let t = self.cx.field_type(p, i, x);
            (self.l.o.proj(v, if i == 0 { "0" } else { "1" }), t, Some(self.sh(Shape::Pi(Some(a), b))))
        } else {
            let w = self.cx.quiet(|c| c.whnf(at.unwrap_or(p)));
            let (f, xs) = self.cx.spine(w);
            let c = self.cx.head_const(f).unwrap();
            if c == self.known.and || c == self.known.iff {
                let h = self.coerce(v, s, p, EL, w);
                let (a, b) = (self.val(xs[0]), self.val(xs[1]));
                let and = c == self.known.and;
                let r = self.base(match (and, i) { (true, 0) => "∧ᵖ_left", (true, _) => "∧ᵖ_right", (false, 0) => "↔ᵖ_mp", _ => "↔ᵖ_mpr" }, "", &[a, b, h]);
                (r, self.cx.field_type(w, i, x), Some(if and { EL } else { self.sh(Shape::Pi(Some(EL), EL)) }))
            } else if c == self.known.exists {
                let (t, l) = (self.cx.field_type(w, i, x), self.cx.above(&[w, x]));
                let (h, a) = (self.cx.local(l, w, 0), self.cx.local(l, xs[0], 0));
                let q = self.cx.beta(xs[1], &[a]);
                let b = self.cx.local(l + 1, q, 0);
                let (motive, minor) = (self.cx.bind(Lam, &[h], t), self.cx.bind(Lam, &[a, b], if i == 0 { a } else { b }));
                let Const(_, ls) = self.cx.n(f) else { unreachable!() };
                let ls = self.cx.ls(ls);
                let e = self.cx.call("Exists.rec", &ls, &[xs[0], xs[1], motive, minor, x]);
                (self.check(e, t, EL), t, Some(EL))
            } else {
                let rec = self.sh(Shape::Rec);
                let h = self.coerce(v, s, p, rec, w);
                let h = self.named_term(h, rec, w, |_, h| h);
                self.field(h, w, i, x)
            }
        };
        self.l.in_proof = was;
