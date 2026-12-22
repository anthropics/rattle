


                (b, s.result) = (rs.pop().unwrap(), rs.pop().unwrap());
                bs.push(Binder { mode: Mode::Explicit, name, var, ty: if code { self.local_ty(x, true) } else { tys[i] } });
                for (x, t) in s.binders.iter_mut().zip(rs) { x.ty = t }
                if (code && tag != UNBUNDLED) || self.l.vars.contains_key(&(x, code)) { continue }
                if code && !codes[i] { continue }
                let hint = self.l.o.text(self.l.o.vars[var as usize].hint).to_string();
                let mut name = crate::names::names().param(&hint);
                let mut rs: Vec<A> = plain.0.iter().map(|b| b.ty).chain([plain.1, b]).collect();
                let s = &mut done.slots[0];
                let v = self.l.o.new_var(if code { &p.code } else { &p.name }, (xs.len() as u32 + 1) * 2 + code as u32);
                let var = self.v(x, code);
                self.l.vars.insert((x, code), v);
                self.state_all(&mut rs, Some(&[]));
                while bs.iter().any(|b: &Binder| b.name == name) { name = crate::names::names().param(&format!("{name}'")) }
            (main, self.codes_in(&xs, &terms))
            (Res::Former, Sort(l)) => { let l = level::alevel(&mut self.cx, l); self.l.o.univ(&l) }
            (Res::Proof(s), _) => self.form_ty(s, r),
            (s.body, s.abbrev, s.unfolding) = (Body::Term(code), true, if abbrev { line.clone() } else { vec![name] });
            _ => self.ty(r),
            _ => { self.l.in_body = !self.cx.names_large(b); let t = self.data_arg(b, r); self.l.in_body = false; (t, None) }
            done.sig_needs = self.items_of(t);
            done.slots = crate::ind::slots(self, item);
            done.slots.push(slot(n, "data", binders.clone(), u, Body::Record(vec![("out".into(), v, e)]), false, vec![]));
            done.slots.push(slot(n, "def", bs, result, Body::Hole, false, vec![]));
            for code in [false, true] {
            for code in [false, true] {
            for i in self.items_of(t) { if !needs.contains(&i) { needs.push(i) } }
            h
            if !crate::sig::shown(c) && self.line(&needs).is_empty() {
            if !r.contains(&u.item) { r.push(u.item) }
            if decl(c).proj.is_some() { continue }
            if let LetLocal(..) = self.cx.n(e) { fail!("let", "a proof under a let can't become a lemma") }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
            if let Some(row) = base::row(i, "main") { if row.open == "unfoldable" { r.push(row.antt.clone()) } continue }
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if self.open.is_some_and(|o| o.contains(&i)) { continue }
            if sigs::on() { if let Err(f) = attempt(|| self.held(item, &mut done)) { done.fail = Some(f) } }
            if takes[i] { r.push(Binder { mode: Mode::Inst, name: p.code.clone(), var: self.v(xs[i], true), ty: self.local_ty(xs[i], true) }) }
            let (b, code) = self.body(c, ls, &xs, r, sig.res);
            let (c, ls) = self.own(item);
            let (e, v, u) = (self.l.o.call("El", "", &[f]), self.l.o.new_var("out", 0), self.l.o.univ("0"));
            let (f, vs) = (self.var(x, false), ys.iter().map(|&y| self.var(y, false)).collect::<Vec<_>>());
            let (result, bs, n) = (self.l.o.call("Coded", &l, &[f]), self.binders(&xs, &sig, &sig.coded_takes, true), self.name(item, "coded"));
            let (u, v) = (self.local_ty(y, false), self.v(y, false));
            let (xs, r) = self.open_sig(t, sig);
            let a = self.cx.inst(a, &xs);
            let Const(c, ls) = self.cx.n(e) else { unreachable!() };
            let f = self.at_vars(f, &binders);
            let f = self.at_vars(f, &binders);
            let f = self.l.o.apps(f, &vs);
            let f = self.l.o.global(&name, &levels.join(", "));
            let f = self.own_global(item, "code");
            let f = self.own_global(item, "main");
            let g = self.first_tag(d);
            let h = self.at_vars(f, &bs);
            let item = self.l.item;
            let l = level::alevel(&mut self.cx, l);
            let levels = level::level_params(item);
            let m = self.cx.mark();
            let main = self.codes_in(&xs, &terms);
            let mode = sig.mode(p, coded);
            let mut terms: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
            let n = self.name(item, "form");
            let name = base::item_name(item, &format!("aux{}", self.l.aux.len() + 1));
            let part = if self.sig(i).res == Res::Pred { "code" } else { "main" };
            let Pi(a, b) = self.cx.n(t) else { unreachable!() };
            let s = done.slots.last_mut().unwrap();
            let Sort(l) = self.cx.n(r) else { unreachable!() };
            let t = self.cx.const_type(c, ls);
            let t = self.cx.take(m);
            let t = self.cx.take(m);
            let tag = match p.kind { PK::Data => DATA, PK::Type { .. } => UNBUNDLED, PK::Proof(s) => proof_tag(s) };
            let u = level::resolve(&mut self.cx, c, ls);
            let x = self.cx.local(xs.len() as u32 + 1, a, tag);
            let y = self.fresh(t, d, g, &[x, *ys.last().unwrap_or(&x)]);
            r = self.l.o.mk(AN::Pi(v, u, r));
            r.push(Binder { mode, name: p.name.clone(), var: self.v(xs[i], false), ty: self.local_ty(xs[i], false) });
            r.push(self.name(i, part));
            Res::Former => (self.ty(b), Some(self.code(b))),
            Res::Proof(s) => { (self.l.in_proof, self.l.split.whole) = (true, Some(b)); let t = self.check_repaired(b, r, s); let t = self.wrap(t); self.l.in_proof = false; (t, None) }
            return done;
            return;
            self.l.aux.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: bs, result, body: Body::Term(r), abbrev: false, unfolding: line, mutual: 0 });
            self.l.in_proof = false;
            self.l.in_proof = true;
            self.l.o.call("Coded", &l, &[f])
            t = b;
            t = self.cx.inst(b, &[y]);
            terms.extend(code);
            terms.push(b);
            terms.push(self.result(r, sig.res));
            xs.push(x);
            ys.push(y);
            }
            }
            } else { b = self.state_types(b, None) }
        (level::item_const(item).0, self.cx.levels(&own))
        (s.body, s.abbrev, s.unfolding) = (Body::Term(b), abbrev, line);
        (xs, r)
        done
        done.sig_needs = self.items_of(t);
        done.slots.push(slot(name.clone(), if proof { "thm" } else { "def" }, binders.clone(), result, Body::Hole, false, vec![]));
        done.slots.splice(0..0, aux);
        f
        for &i in items {
        for &y in ys.iter().rev() {
        for (i, &x) in xs.iter().enumerate() {
        for (i, p) in sig.params.iter().enumerate().take(xs.len()) {
        for b in &mut binders { b.ty = self.state_types(b.ty, Some(&[])) }
        for b in bs { let x = self.l.o.var(b.var); f = self.l.o.named(f, b.mode, &b.name, x) }
        for e in self.cx.needs(t).unfold {
        for p in &sig.params {
        for t in std::mem::take(&mut self.l.sig_extra) { let r = self.items_of(t); done.extra_needs.extend(&r); done.sig_needs.extend(r) }
        h
        if !proof { b = self.state_types(b, Some(&needs)); code = code.map(|x| self.state_types(x, Some(&needs))); self.cx.drop_to(m) }
        if !proof { done.data_needs = needs }
        if base::is_base(item) {
        if d.proj.is_some() && sig.res != Res::Pred { return }
        if let Err(f) = attempt(|| self.slots(item, proofs, &mut done)) { done.fail = Some(f) }
        if let Some(&h) = self.l.hoisted.get(&(r, p)) { return h }
        if let Some(code) = code {
        if line.is_empty() { return r }
        if matches!(d.kind, Kind::Ind(_) | Kind::Ctor { .. } | Kind::Rec(_)) {
        if proof && !proofs { return }
        if proof {
        if self.l.types.1 { fail!("internal", "the type of a let can't have a lemma of its own") }
        if sig.res == Res::Former {
        if sig.res == Res::Pred && sig.form {
        if tag == DATA { return self.ty(a) }
        if tag > 1 { return self.form_ty(tag - 2, a) }
        items.retain(|&i| !open_by_mark(level::item_const(i).0));
        let (a, tag) = (self.cx.local_type(x), self.cx.tag(x));
        let (c, ls) = self.own(item);
        let (mut b, mut code) = self.body(c, ls, &xs, r, sig.res);
        let (mut t, mut ys) = (a, vec![]);
        let (mut xs, mut todo, mut seen) = (vec![], vec![a, p], Set::default());
        let (n, l) = (self.name(item, part), level::level_params(item).join(", "));
        let (proof, levels) = (matches!(sig.res, Res::Proof(_)), level::level_params(item));
        let (xs, r) = self.open_sig(t, &sig);
        let abbrev = !proof && self.open.is_some_and(|o| o.contains(&item));
        let aux = std::mem::take(&mut self.l.aux);
        let b = self.value_at(c, ls, xs);
        let codes = self.codes_in(&xs, &[&tys[..], &[result, r]].concat());
        let d = decl(c);
        let extra = self.cx.take(m);
        let free = self.l.o.variables(terms);
        let h = if self.open.is_none() { self.l.o.mk(AN::Ann(result, r)) } else {
        let l = level::alevel(&mut self.cx, l);
        let line = if abbrev { vec![] } else { self.line(&needs) };
        let line = self.line(&items);
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let mut binders = self.binders(&xs, &sig, &sig.takes, false);
        let mut bs = vec![];
        let mut done = Done::default();
        let mut items = self.items_of(t);
        let mut needs = self.items_of(t);
        let mut r = if code {
        let mut r = vec![];
        let mut r = vec![];
        let mut r = vec![];
        let mut xs = vec![];
        let name = self.name(item, part);
        let own = level::own_levels(&mut self.cx, item);
        let part = if sig.res == Res::Pred { "code" } else { "main" };
        let plain = (binders.clone(), result);
        let r = attempt(|| {
        let r = self.cx.inst(t, &xs);
        let result = self.form_ty(s, p);
        let result = self.result(r, sig.res);
        let result = self.state_types(result, Some(&[]));
        let s = &mut done.slots[0];
        let sig = self.sig(item);
        let slot = |name: String, kind, binders, result, body, abbrev, unfolding| Slot { name, lean: show(c).into(), kind, levels: levels.clone(), binders, result, body, abbrev, unfolding, mutual: 0 };
        let Some(v) = self.cx.const_value(c, ls) else { fail!("axiom", "{}", show(c)) };
        let Sort(l) = self.cx.n(t) else { unreachable!() };
        let t = self.cx.const_type(c, ls);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let was = self.open.take();
        match (res, self.cx.n(r)) {
        match res {
        r
        r
        r
        r
        r.sort();
        r.unwrap_or_else(|f| std::panic::panic_any(f))
        self.cx.begin(200_000_000);
        self.cx.beta(v, xs)
        self.cx.k.minimize = true;
        self.l = State::default();
        self.l.dear |= self.cx.is_dear(t);
        self.l.hoisted.insert((r, p), h);
        self.l.item = item;
        self.l.item = item;
        self.l.o.global(&n, &l)
        self.l.sig_extra.push(extra);
        self.open = was;
        while let Pi(d, b) = self.cx.n(t) {
        while let Some(e) = todo.pop() {
        xs.iter().map(|&x| self.cx.tag(x) == UNBUNDLED && free.contains(&self.v(x, true))).collect()
        xs.sort_by_key(|&x| self.cx.level(x));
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
        }
        } else { self.l.o.univ(&l) };
        });
        };
    /// A proof r of p that stands in data, and whose check needs t. If t has a shut definition, the proof becomes a lemma with an unfolding line of its own.
    /// For each x: does its code stand in the terms?
    /// Opens the telescope of the type t, from level 1.
    /// The AnTT type of a local; for an unbundled type, of its carrier or of its code.
    /// The binders of a signature. takes: which codes it takes. coded: it is the code of a type.
    /// The body as terms: the main one, and the code of a type.
    /// The definitions that a trace unfolds. Projection functions are left out, since their uses are translated as projections.
    /// The head at the variables of its telescope.
    /// The item's constant and its levels.
    /// The item's own constant, as a use names it.
    /// The names for an unfolding line.
    /// The part of sig_needs that comes from the statements of hoisted proofs.
    /// The slots of an item. proofs: theorems' bodies too.
    /// The type at the end of a signature.
    /// What must unfold in the signatures, and in the body outside proofs.
    /// Which codes the translation mentions: in the main part, and in the code of a type.
    fn body(&mut self, c: Name, ls: Ls, xs: &[E], r: E, res: Res) -> (A, Option<A>) {
    fn slots(&mut self, item: ItemId, proofs: bool, done: &mut Done) {
    fn value_at(&mut self, c: Name, ls: Ls, xs: &[E]) -> E {
    pub extra_needs: Vec<ItemId>,
    pub fail: Option<Fail>,
    pub fn at_vars(&mut self, mut f: A, bs: &[Binder]) -> A {
    pub fn binders(&mut self, xs: &[E], sig: &Sig, takes: &[bool], coded: bool) -> Vec<Binder> {
    pub fn body_takes(&mut self, item: ItemId, sig: &Sig) -> (Vec<bool>, Vec<bool>) {
    pub fn codes_in(&mut self, xs: &[E], terms: &[A]) -> Vec<bool> {
    pub fn hoist(&mut self, r: A, a: E, p: E, s: Sh, t: T) -> A {
    pub fn items_of(&mut self, t: T) -> Vec<ItemId> {
    pub fn line(&mut self, items: &[ItemId]) -> Vec<String> {
    pub fn local_ty(&mut self, x: E, code: bool) -> A {
    pub fn open_sig(&mut self, mut t: E, sig: &Sig) -> (Vec<E>, E) {
    pub fn own(&mut self, item: ItemId) -> (Name, Ls) {
    pub fn own_global(&mut self, item: ItemId, part: &'static str) -> A {
    pub fn result(&mut self, r: E, res: Res) -> A {
    pub fn translate(&mut self, item: ItemId, proofs: bool) -> Done {
    pub sig_needs: Vec<ItemId>, pub data_needs: Vec<ItemId>,
    pub slots: Vec<Slot>,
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
    }
#[derive(Default)]
#[path = "sigs.rs"]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A type-valued definition gives the type and its code, a predicate its code in Ω and a record. Inductive types are ind.rs's.
//! Translates an item (level.rs) into AnTT declarations (out.rs's slots), and tells what each needs unfolded.
impl Tr {
pub mod sigs;
pub struct Done {
pub use crate::kernel::open_by_mark;
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::T;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
}
}
