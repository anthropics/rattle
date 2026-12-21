// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Translates an item (level.rs) into AnTT declarations (out.rs's slots), and tells what each needs unfolded.
//! A type-valued definition gives the type and its code, a predicate its code in Ω and a record. Inductive types are ind.rs's.
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::T;
pub use crate::kernel::open_by_mark;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
#[path = "sigs.rs"]
pub mod sigs;

#[derive(Default)]
pub struct Done {
    pub slots: Vec<Slot>,
    /// What must unfold in the signatures, and in the body outside proofs.
    pub sig_needs: Vec<ItemId>, pub data_needs: Vec<ItemId>,
    /// The part of sig_needs that comes from the statements of hoisted proofs.
    pub extra_needs: Vec<ItemId>,
    pub fail: Option<Fail>,
}

impl Tr {
    /// The item's constant and its levels.
    pub fn own(&mut self, item: ItemId) -> (Name, Ls) {
        let own = level::own_levels(&mut self.cx, item);
        (level::item_const(item).0, self.cx.levels(&own))
    }
    /// The item's own constant, as a use names it.
    pub fn own_global(&mut self, item: ItemId, part: &'static str) -> A {
        let (n, l) = (self.name(item, part), level::level_params(item).join(", "));
        self.l.o.global(&n, &l)
    }
    /// Opens the telescope of the type t, from level 1.
    pub fn open_sig(&mut self, mut t: E, sig: &Sig) -> (Vec<E>, E) {
        let mut xs = vec![];
        for p in &sig.params {
            let Pi(a, b) = self.cx.n(t) else { unreachable!() };
            let a = self.cx.inst(a, &xs);
            let tag = match p.kind { PK::Data => DATA, PK::Type { .. } => UNBUNDLED, PK::Proof(s) => proof_tag(s) };
            let x = self.cx.local(xs.len() as u32 + 1, a, tag);
            for code in [false, true] {
                if (code && tag != UNBUNDLED) || self.l.vars.contains_key(&(x, code)) { continue }
                let v = self.l.o.new_var(if code { &p.code } else { &p.name }, (xs.len() as u32 + 1) * 2 + code as u32);
                self.l.vars.insert((x, code), v);
            }
            xs.push(x);
            t = b;
        }
        let r = self.cx.inst(t, &xs);
        (xs, r)
    }
    /// The AnTT type of a local; for an unbundled type, of its carrier or of its code.
    pub fn local_ty(&mut self, x: E, code: bool) -> A {
        let (a, tag) = (self.cx.local_type(x), self.cx.tag(x));
        if tag == DATA { return self.ty(a) }
        if tag > 1 { return self.form_ty(tag - 2, a) }
        let (mut t, mut ys) = (a, vec![]);
        while let Pi(d, b) = self.cx.n(t) {
            let g = self.first_tag(d);
            let y = self.fresh(t, d, g, &[x, *ys.last().unwrap_or(&x)]);
            ys.push(y);
            t = self.cx.inst(b, &[y]);
        }
        let Sort(l) = self.cx.n(t) else { unreachable!() };
        let l = level::alevel(&mut self.cx, l);
        let mut r = if code {
            let (f, vs) = (self.var(x, false), ys.iter().map(|&y| self.var(y, false)).collect::<Vec<_>>());
            let f = self.l.o.apps(f, &vs);
            self.l.o.call("Coded", &l, &[f])
        } else { self.l.o.univ(&l) };
        for &y in ys.iter().rev() {
            let (u, v) = (self.local_ty(y, false), self.v(y, false));
            r = self.l.o.mk(AN::Pi(v, u, r));
        }
        r
    }
    /// The binders of a signature. takes: which codes it takes. coded: it is the code of a type.
    pub fn binders(&mut self, xs: &[E], sig: &Sig, takes: &[bool], coded: bool) -> Vec<Binder> {
        let mut r = vec![];
        for (i, p) in sig.params.iter().enumerate().take(xs.len()) {
            let mode = sig.mode(p, coded);
            r.push(Binder { mode, name: p.name.clone(), var: self.v(xs[i], false), ty: self.local_ty(xs[i], false) });
            if takes[i] { r.push(Binder { mode: Mode::Inst, name: p.code.clone(), var: self.v(xs[i], true), ty: self.local_ty(xs[i], true) }) }
        }
        r
    }
    /// For each x: does its code stand in the terms?
    pub fn codes_in(&mut self, xs: &[E], terms: &[A]) -> Vec<bool> {
        let free = self.l.o.variables(terms);
        xs.iter().map(|&x| self.cx.tag(x) == UNBUNDLED && free.contains(&self.v(x, true))).collect()
    }
    /// The head at the variables of its telescope.
    pub fn at_vars(&mut self, mut f: A, bs: &[Binder]) -> A {
        for b in bs { let x = self.l.o.var(b.var); f = self.l.o.named(f, b.mode, &b.name, x) }
        f
    }
    /// The definitions that a trace unfolds. Projection functions are left out, since their uses are translated as projections.
    pub fn items_of(&mut self, t: T) -> Vec<ItemId> {
        let mut r = vec![];
        self.l.dear |= self.cx.is_dear(t);
        for e in self.cx.needs(t).unfold {
            let Const(c, ls) = self.cx.n(e) else { unreachable!() };
            if decl(c).proj.is_some() { continue }
            let u = level::resolve(&mut self.cx, c, ls);
            if !r.contains(&u.item) { r.push(u.item) }
        }
        r
    }
    /// The names for an unfolding line.
    pub fn line(&mut self, items: &[ItemId]) -> Vec<String> {
        let mut r = vec![];
        for &i in items {
            if let Some(row) = base::row(i, "main") { if row.open == "unfoldable" { r.push(row.antt.clone()) } continue }
            if self.open.is_some_and(|o| o.contains(&i)) { continue }
            let part = if self.sig(i).res == Res::Pred { "code" } else { "main" };
            r.push(self.name(i, part));
        }
        r.sort();
        r
    }
    /// A proof r of p that stands in data, and whose check needs t. If t has a shut definition, the proof becomes a lemma with an unfolding line of its own.
    pub fn hoist(&mut self, r: A, a: E, p: E, s: Sh, t: T) -> A {
        let mut items = self.items_of(t);
        items.retain(|&i| !open_by_mark(level::item_const(i).0));
        let line = self.line(&items);
        if line.is_empty() { return r }
        if let Some(&h) = self.l.hoisted.get(&(r, p)) { return h }
        if self.l.types.1 { fail!("internal", "the type of a let can't have a lemma of its own") }
        let (mut xs, mut todo, mut seen) = (vec![], vec![a, p], Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if let LetLocal(..) = self.cx.n(e) { fail!("let", "a proof under a let can't become a lemma") }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        xs.sort_by_key(|&x| self.cx.level(x));
        let m = self.cx.mark();
        let result = self.form_ty(s, p);
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let codes = self.codes_in(&xs, &[&tys[..], &[result, r]].concat());
        let mut bs = vec![];
        for (i, &x) in xs.iter().enumerate() {
            for code in [false, true] {
                if code && !codes[i] { continue }
