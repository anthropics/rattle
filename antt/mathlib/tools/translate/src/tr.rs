// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The translation of terms: val, ty and code for data, check and infer for proofs.
//! Wherever antt will compare two types, the kernel compares Lean's, and its trace tells what to unfold or where to cast.
use crate::env::*;
use crate::fail;
use crate::kernel::T;
use crate::level::{self, ItemId, Use};
use crate::base::{field_label, item_name};
use crate::out::*;
use crate::sig::*;
use crate::stated::Has;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::Arc;

/// The tags of locals: a datum, a type that is given as carrier and code, or a proof in a shape.
pub const DATA: u32 = 0;
pub const UNBUNDLED: u32 = 1;
pub fn proof_tag(s: Sh) -> u32 { s + 2 }

#[derive(Clone, Default)]
pub struct Known { pub eq: Name, pub and: Name, pub iff: Name, pub or: Name, pub not: Name, pub exists: Name, pub tru: Name, pub fals: Name,
    pub ne: Name, pub ge: Name, pub gt: Name, pub id: Name, pub nat: Name, pub refl: Name, pub rfl: Name, pub and_intro: Name, pub iff_intro: Name, pub let_fun: Name, pub ndrec: Name }
/// The type that Lean's id states is left out if it is at most this many unfoldings from the type that antt will meet.
const NEAR: usize = 8;
/// The three readings of a term that is no proof.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Want { Val, Ty, Code }

/// What one declaration's translation keeps.
#[derive(Default)]
pub struct State {
    pub o: Out,
    /// The variable of a local, or of its code.
    pub vars: Map<(E, bool), V>,
    pub hints: Map<E, Name>,
    /// The results so far, each with its trace. A bool in a key is in_proof.
    pub data: Map<(E, Want, bool), (A, T)>,
    pub inferred: Map<E, (A, Sh, E, T)>,
    checked: Map<(E, E, Sh), (A, T)>,
    forms: Map<(E, Sh, bool), (A, T)>,
    projected: Map<(E, E, u32, bool), ((A, E, Option<Sh>), T)>,
    literals: Map<(E, E, bool), (A, T)>,
    pub in_proof: bool,
    /// In the body of a definition, where recursors are written as elim.
    pub in_body: bool,
    /// antt would run a costly operation on numerals in unary (DEAR in kernel.rs).
    pub dear: bool,
    /// What the statements of hoisted proofs need.
    pub sig_extra: Vec<T>,
    pub hoisted: Map<(A, E), A>,
    /// The parts of items that the text names.
    pub used: Set<(ItemId, &'static str)>,
    /// Slots made on the way.
    pub aux: Vec<Slot>,
    pub item: ItemId,
    pub paths: crate::paths::Memo,
    pub dims: Map<u32, V>,
    pub split: crate::split::Split,
    pub calls: crate::wrap::Calls,
    /// The variable of λ x _ _. x, the proof that a type whose elements all convert is a proposition.
    pub any: Option<V>,
    pub types: crate::stated::Types,
}
impl State {
    /// Before a second translation of a proof.
    pub fn forget_proofs(&mut self) {
        self.data.retain(|k, _| !k.2); self.forms.retain(|k, _| !k.2); self.projected.retain(|k, _| !k.3); self.literals.retain(|k, _| !k.2);
        self.inferred.clear(); self.checked.clear(); self.split.steps.clear(); self.split.closed.clear(); self.paths = Default::default();
    }
}
pub struct Tr {
    pub cx: Cx,
    pub l: State,
    pub shapes: Shapes,
    pub known: Known,
    pub uses: Map<(Name, Ls), (Use, Arc<Sig>)>,
    record_sorts: Map<(Name, Ls), Option<L>>,
    pub congrs: Map<Name, Option<std::rc::Rc<crate::lines::Congr>>>,
    pub may_form: Map<(Name, Ls), Vec<(usize, usize)>>,
    pub formed: Map<(Name, Ls, Vec<(usize, Sh)>), Arc<Sig>>,
    /// In the second pass: the definitions that unfold everywhere.
    pub open: Option<&'static Set<ItemId>>,
    /// For a second translation of a proof, in which costly operations on numerals count as hard.
    pub other: Option<Box<Tr>>,
}

impl Tr {
    pub fn new() -> Tr {
        let f = |s: &str| find(s).unwrap_or(u32::MAX);
        Tr { cx: Cx::default(), l: State::default(), shapes: Shapes::default(), uses: Map::default(), record_sorts: Map::default(), congrs: Map::default(), may_form: Map::default(), formed: Map::default(), open: None, other: None,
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
        let flags = (self.cx.k.mode, self.cx.k.eager);
        let r = attempt(|| f(self));
        (self.cx.k.mode, self.cx.k.eager) = flags;
        self.l = saved;
        (self.cx.k.trail, self.cx.k.steps) = (trail, steps);
        r
    }
    /// The name of a part of an item, which the text will use.
    pub fn name(&mut self, item: ItemId, part: &'static str) -> String { self.l.used.insert((item, part)); item_name(item, part) }
    pub fn global(&mut self, u: &Use, part: &'static str) -> A { let n = self.name(u.item, part); self.l.o.global(&n, &u.alevels) }
    /// A call of a name of the base.
    pub fn base(&mut self, name: &str, levels: &str, xs: &[A]) -> A {
        self.l.o.call(name, levels, xs)
    }

    // Variables
    /// The variable of the local x, or of its code.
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
    fn named_local(&mut self, b: E, l: u32, ty: E, tag: u32) -> E {
        let n = self.cx.binder_name(b);
        let x = self.cx.local(l, ty, tag);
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
    /// The same as a sort of Lean's; None for level 0.
    pub fn form_sort(&mut self, s: Sh, p: E) -> Option<L> {
        fn go(t: &mut Tr, s: Sh, p: E, acc: &mut Vec<L>) {
            let s = t.shape(s);
            if s == Shape::Rec { acc.extend(t.record_sort(p)) }
            if matches!(s, Shape::El | Shape::Rec | Shape::True | Shape::False) { return }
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
    /// form_sort of the record of the predicate at the head of p.
    fn record_sort(&mut self, p: E) -> Option<L> {
        let Const(c, ls) = self.cx.n(self.cx.head(p)) else { unreachable!() };
        let Kind::Ind(d) = &decl(c).kind else { return None };
        if !d.structure_like() { return None }
        if let Some(&r) = self.record_sorts.get(&(c, ls)) { return r }
        let (sig, t) = (self.use_sig(d.ctors[0], ls).1, self.cx.const_type(d.ctors[0], ls));
        let xs = self.cx.open_pis(t, 1, sig.params.len()).0;
        let (mut r, proofs) = (None, sig.params[d.params..].iter().all(|q| matches!(q.kind, PK::Proof(_))));
        for (i, q) in sig.params.iter().enumerate().skip(d.params) {
            let (PK::Proof(s), true) = (q.kind, proofs) else { continue };
            let a = self.cx.local_type(xs[i]);
            if let Some(l) = self.form_sort(s, a) { r = Some(r.map_or(l, |k| self.cx.lmk(LN::Max(k, l)))) }
        }
        self.record_sorts.insert((c, ls), r);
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
        if self.cx.is_hard(t) { return crate::paths::cast(self, term, from, to, proof, t) }
        self.cx.push(t);
        if proof && t != 0 && self.l.in_proof { if let Some(r) = crate::paths::over_numerals(self, term, from, to) { return r } }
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
    /// The value of e: a code in Ω for a proposition, an element of U for a type.
    pub fn val(&mut self, e: E) -> A { self.data(e, Want::Val) }
    /// The AnTT type of the elements of t.
    pub fn ty(&mut self, t: E) -> A { self.data(t, Want::Ty) }
    /// An element of Coded (ty t).
    pub fn code(&mut self, t: E) -> A { self.data(t, Want::Code) }
    fn data(&mut self, e: E, want: Want) -> A {
        let key = (e, want, self.l.in_proof);
        if let Some(&(a, t)) = self.l.data.get(&key) { self.cx.push(t); return a }
        deep();
        let m = self.cx.mark();
        let a = self.data_new(e, want);
        let t = self.cx.take(m);
        self.cx.push(t);
        self.has_own(a, match want { Want::Val => Has::TypeOf(e), Want::Ty => Has::Universe(e), Want::Code => Has::Code(e) }, t);
        self.l.data.insert(key, (a, t));
        a
    }
    fn bundle(&mut self, t: E) -> A {
        let (l, a, c) = (self.alev(t), self.ty(t), self.code(t));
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
                if want == Want::Ty { return self.l.o.mk(AN::Pi(v, ta, tb)) }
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
            Let(_, v, b) => { let b = self.cx.inst_spelled(b, &[v]); self.data(b, want) }
            Nat(n) => { let n = self.cx.nats[n as usize].clone(); self.l.o.nat(n) }
            Str(s) => { let s = self.cx.strs[s as usize].clone(); let e = self.spell(&s); self.val(e) }
            Var(_) => unreachable!(),
            _ => self.apply(e, want),
        }
    }
    /// A string literal as Lean's kernel expands it.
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
        if let Some(r) = self.literal(a, dom) { return r }
        let t = self.cx.infer(a);
        let (v, m) = (self.val(a), self.cx.mark());
        let r = self.conv(v, t, dom, false);
        let t = self.cx.squash(m);
        self.has(r, Has::Type(dom), t, 1);
        r
    }
    /// A constructor at all its arguments, perhaps under λs, as a record or as the data type's own constructor. Its fields are checked at the parameters that dom gives.
    fn literal(&mut self, a: E, dom: E) -> Option<A> {
        if let Lam(d, b) = self.cx.n(a) {
            let mut end = b;
            while let Lam(_, r) = self.cx.n(end) { end = r }
            let Pi(d2, b2) = self.cx.n(dom) else { return None };
            if !self.cx.is_ctor_app(end) { return None }
            let key = (a, dom, self.l.in_proof);
            if let Some(&(r, t)) = self.l.literals.get(&key) { self.cx.push(t); return Some(r) }
            let m = self.cx.mark();
            if !self.soft(d, d2) { return None }
            let tag = self.first_tag(d);
            let x = self.fresh(a, d, tag, &[a, dom]);
            let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x]));
            let (v, r) = (self.v(x, false), self.data_arg(b, b2));
            let (r, t) = (self.l.o.lam(v, r), self.cx.squash(m));
            self.l.literals.insert(key, (r, t));
            return Some(r);
        }
        let c = self.cx.head_const(a)?;
        let Kind::Ctor { ind: s, params, fields } = decl(c).kind else { return None };
        let record = crate::kernel::ci(s).eta;
        if self.cx.head_n(a).1 != params + fields || if record { fields == 0 } else { ind(s).indices > 0 || ind(s).structure_like() || s == self.known.nat || show(s) == "Bool" } { return None }
        let key = (a, dom, self.l.in_proof);
        if let Some(&(r, t)) = self.l.literals.get(&key) { self.cx.push(t); return Some(r) }
        let m = self.cx.mark();
        let w = self.cx.whnf(dom);
        let t = self.cx.squash(m);
        let (h, mut ys) = self.cx.spine(w);
        let Const(s2, ls) = self.cx.n(h) else { self.cx.drop_to(m); return None };
        if s2 != s || ys.len() != params || self.cx.is_hard(t) { self.cx.drop_to(m); return None }
        let (u, (_, sig)) = (self.use_sig(s, ls).0, self.use_sig(c, ls));
        if sig.res != Res::Data || sig.params.len() != params + fields || record && crate::base::is_base(u.item) && crate::base::row(u.item, "fields").is_none() { self.cx.drop_to(m); return None }
        let con = if record { None } else { let Some(f) = crate::ind::con_name(self, c, ls) else { self.cx.drop_to(m); return None }; Some(f) };
        let (xs, mut t) = (self.cx.spine(a).1, self.cx.const_type(c, ls));
        // A term that has this type by a hard step must be repaired.
        if xs[..params] != ys[..] {
            let (k, u) = (self.cx.mark(), self.cx.infer(a));
            let soft = self.soft(u, dom);
            self.cx.drop_to(if soft { k } else { m });
            if !soft { return None }
        }
        for _ in 0..params { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        let (mut labels, mut vs) = (vec![], vec![]);
        for i in 0..fields {
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let (d, x) = (self.cx.inst_spelled(d, &ys), xs[params + i]);
            vs.push(match sig.params[params + i].kind { PK::Proof(s) => self.proof_arg(x, d, s), _ => self.data_arg(x, d) });
            if record { labels.push(self.l.o.sym(&field_label(u.item, i))) }
            ys.push(x);
            t = b;
        }
        let ty = self.ty(dom);
        let r = if let Some(f) = con { self.l.o.apps(f, &vs) } else { let (ls, vs) = (self.l.o.list(&labels), self.l.o.list(&vs)); self.l.o.mk(AN::Record(ls, vs)) };
        let r = self.l.o.optional(ty, r);
        let t = self.cx.squash(m);
        self.l.literals.insert(key, (r, t));
        Some(r)
    }
    /// An argument of a first-class function.
    pub fn first_arg(&mut self, a: E, dom: E) -> A { if self.cx.is_prop(dom) { self.proof_arg(a, dom, EL) } else { self.data_arg(a, dom) } }
    /// A proof as an argument, in data or in a proof.
    pub fn proof_arg(&mut self, a: E, p: E, s: Sh) -> A {
        if self.l.in_proof { return self.check(a, p, s) }
        let m = self.cx.mark();
        self.l.in_proof = true;
        let r = self.check(a, p, s);
        self.l.in_proof = false;
        let t = self.cx.take(m);
        if t == 0 { r } else { self.hoist(r, a, p, s, t) }
    }
    /// The carrier or the code of a family, as a function of its arguments.
    pub fn family_arg(&mut self, a: E, dom: E, arity: u32, want: Want, form: Sh) -> A {
        if arity == 0 { return if form != EL { self.form_ty(form, a) } else { self.data(a, want) } }
        if matches!(self.cx.n(a), Local(_, t, UNBUNDLED) if self.family(t).is_some_and(|f| f.0 == arity)) { return self.var(a, want == Want::Code) }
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
        let r = if form != EL { self.form_ty(form, b) } else { self.data(b, want) };
        let vs: Vec<V> = xs.iter().map(|&x| self.v(x, false)).collect();
        vs.iter().rev().fold(r, |r, &v| self.lam(v, r))
    }
    /// The head at the arguments of its telescope, and the type of what is left. coded: explicit parameters become implicit (a code instance).
    pub fn telescope(&mut self, mut f: A, mut t: E, sig: &Sig, takes: &[bool], args: &[E], coded: bool) -> (A, E) {
        let n = args.len().min(sig.params.len());
        let named = (0..n).rposition(|i| coded || sig.params[i].mode != Mode::Explicit || takes[i]).map_or(NONE as usize, |i| i + 1);
        for (i, p) in sig.params[..n].iter().enumerate() {
            if i == named { self.has(f, Has::Rest(t), 0, 0) }
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let (dom, a) = (self.cx.inst_spelled(d, &args[..i]), args[i]);
            t = b;
            let (mut mode, mut name, mut code) = (sig.mode(p, coded), &p.name, (p.code_mode, &p.code));
            if let (true, Some(c)) = (coded, &p.coded) { (mode, name) = (c.0, &c.1); if let Some(k) = &c.2 { code = (k.0, &k.1) } }
            let x = match p.kind {
                PK::Data => self.data_arg(a, dom),
                PK::Proof(s) => self.proof_arg(a, dom, s),
                PK::Type { arity } => {
                    let (u, x) = (self.cx.infer(a), self.family_arg(a, dom, arity, Want::Ty, sig.forms.iter().find(|f| f.0 == i).map_or(EL, |f| f.1)));
                    self.conv(x, u, dom, false)
                }
            };
            f = self.l.o.named(f, mode, name, x);
            if let (PK::Type { arity }, true) = (p.kind, takes[i]) {
                let c = self.family_arg(a, dom, arity, Want::Code, EL);
                f = self.l.o.named(f, code.0, code.1, c);
            }
        }
        (f, self.cx.inst_spelled(t, &args[..n]))
    }
    /// f : t at arguments beyond a signature, where types are bundled and proofs are El.
    pub fn first_apply(&mut self, mut f: A, mut t: E, args: &[E]) -> A {
        for &a in args {
            let (g, d, b) = self.as_pi(f, t, false);
            let x = self.first_arg(a, d);
            f = self.l.o.app(g, x);
            t = self.cx.inst(b, &[a]);
        }
        f
    }
    /// A projection function at its structure, as a projection. The structure's type is held to the parameters that are written.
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
        let (_, sig) = self.use_sig(ind.ctors[0], ls);
        let kind = sig.params[ind.params + i as usize].kind;
        let (u, _) = self.use_sig(s, ls);
        let label = field_label(u.item, i as usize);
        (crate::ind::project(self, v, w, i as usize).unwrap_or_else(|| self.l.o.proj(v, &label)), self.cx.field_type(w, i, x), if let PK::Proof(h) = kind { Some(h) } else { None })
    }
    fn project_proof(&mut self, i: u32, x: E, at: Option<E>) -> (A, E, Option<Sh>) {
        let was = std::mem::replace(&mut self.l.in_proof, true);
        let (v, s, p) = self.infer(x);
        let r = if let Shape::And(a, b) = self.shape(s) {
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
