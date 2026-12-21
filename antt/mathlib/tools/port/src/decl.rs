// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Translates an item (level.rs) into AnTT declarations (out.rs's slots).
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::{boxed, boxes, Boxed, T};
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
#[path = "sigs.rs"]
pub mod sigs;

#[derive(Default)]
pub struct Done { pub slots: Vec<Slot>, pub sig_needs: Vec<ItemId>, pub data_needs: Vec<ItemId>, /// of hoisted proofs' statements
    pub extra_needs: Vec<ItemId>, pub fail: Option<Fail> }

/// It unfolds everywhere by Lean's marks.
pub fn open_by_mark(c: Name) -> bool { marked(decl(c)) }

/// The codes that a theorem's proof names.
static TAKES: std::sync::LazyLock<Vec<std::sync::OnceLock<Box<(Vec<bool>, Vec<bool>)>>>> = std::sync::LazyLock::new(|| env().names.iter().map(|_| Default::default()).collect());

impl Tr {
    pub fn own(&mut self, item: ItemId) -> (Name, Ls) {
        let own = level::own_levels(&mut self.cx, item);
        (level::item_const(item).0, self.cx.levels(&own))
    }
    /// The item's own constant, as a use names it.
    pub fn own_global(&mut self, item: ItemId, part: &'static str) -> A {
        let (n, l) = (self.name(item, part), level::level_params(item).join(", "));
        self.l.o.global(&n, &l)
    }
    /// The item's levels, without those of propositions that are no types among xs.
    pub fn levels_over(&self, xs: &[E]) -> Vec<String> {
        let (mut r, plain) = (level::level_params(self.l.item), level::plain(level::item_mask(self.l.item).0));
        let from = r.len() - plain.len();
        for (k, p) in plain.iter().enumerate().rev() { if !xs.iter().any(|&x| self.is_plain(x) && self.cx.level(x) as usize == p.0 + 1) { r.remove(from + k); } }
        r
    }
    /// Opens the telescope of the type t, from level 1.
    pub fn open_sig(&mut self, mut t: E, sig: &Sig) -> (Vec<E>, E) {
        let mut xs = vec![];
        for p in &sig.params {
            let Pi(a, b) = self.cx.n(t) else { unreachable!() };
            let a = self.cx.inst(a, &xs);
            let tag = match p.kind { PK::Data => DATA, PK::Type { .. } => UNBUNDLED, PK::Proof(s) => proof_tag(if p.mode != Mode::Inst && sig.params.iter().any(|p| p.plain) { self.shape_of(a, Style::Native, false) } else { s }) };
            let x = self.cx.local(xs.len() as u32 + 1, a, tag);
            for code in [false, true] {
                if (code && tag != UNBUNDLED) || self.l.vars.contains_key(&(x, code)) { continue }
                let v = self.l.o.new_var(if code { &p.code } else { &p.name }, (xs.len() as u32 + 1) * 2 + code as u32);
                self.l.vars.insert((x, code), v);
                if p.anon && !code { self.l.o.anon.insert(v); }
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
        let plain = self.is_plain(x);
        let l = if plain { self.plain_sort(x) } else { l };
        let l = level::alevel(&mut self.cx, l);
        let mut r = if code {
            let (f, vs) = (self.var(x, false), ys.iter().map(|&y| self.var(y, false)).collect::<Vec<_>>());
            let f = self.l.o.apps(f, &vs);
            self.l.o.call(if plain { "Mere" } else { "Coded" }, &l, &[f])
        } else { self.l.o.univ(&l) };
        for &y in ys.iter().rev() {
            let (u, v) = (self.local_ty(y, false), self.v(y, false));
            r = self.l.o.mk(AN::Pi(Mode::Explicit, v, u, r));
        }
        r
    }
    pub fn binders(&mut self, xs: &[E], sig: &Sig, takes: &[bool], coded: bool) -> Vec<Binder> {
        let mut r = vec![];
        for (i, p) in sig.params.iter().enumerate().take(xs.len()) {
            let mode = sig.mode(p, coded);
            r.push(Binder { mode, name: p.name.clone(), var: self.v(xs[i], false), ty: self.local_ty(xs[i], false) });
            if takes[i] { r.push(Binder { mode: p.code_mode, name: p.code.clone(), var: self.v(xs[i], true), ty: self.local_ty(xs[i], true) }) }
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
    pub fn items_of(&mut self, t: T) -> Vec<ItemId> {
        let mut r = vec![];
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
            if let Some(row) = base::row(i, "main") { if row.open == "unfoldable" { r.push(if let Some(h) = base::row(i, "handle") { h.antt.clone() } else if row.antt == "Membership-memᵖ" { "◌∈ᵖ◌".into() } else { row.antt.clone() }) } continue }
            if self.open.is_some_and(|o| o.contains(&i)) { continue }
            // open where it is declared, and else in place
            if self.open.is_some() && { let c = level::item_mask(i).0; open_by_mark(c) && !sealed(c) && !env().casts.contains(&c) && !crate::table::has(i) || show(c).rsplit('.').next().unwrap().starts_with("_aux_") || crate::derive::element(c) } { continue }
            let part = if self.sig(i).res == Res::Pred { "code" } else { "main" };
            r.push(self.name(i, part));
        }
        r.sort();
        r
    }
    /// A proof r of p that stands in data, and whose check needs t.
    pub fn is_hoisted(&mut self, t: T) -> bool {
        let mut items = self.items_of(t);
        items.retain(|&i| !open_by_mark(level::item_const(i).0));
        !self.line(&items).is_empty()
    }
    pub fn hoist(&mut self, r: A, a: E, p: E, s: Sh, t: T) -> A {
        let mut items = self.items_of(t);
        items.retain(|&i| !open_by_mark(level::item_const(i).0));
        let line = self.line(&items);
        if line.is_empty() { return r }
        if let Some(&h) = self.l.hoisted.get(&(r, p)) { return h }
        if self.l.sites.frozen { fail!("inst", "a hoist") }
        let (mut xs, mut todo, mut seen) = (vec![], vec![a, p], Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if matches!(self.cx.n(e), LetLocal(..)) || self.l.rec.me.as_ref().is_some_and(|m| m.x == e) { fail!("let", "a hoist") }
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
                let var = self.v(x, code);
                let hint = self.l.o.text(self.l.o.vars[var as usize].hint).to_string();
                let mut name = crate::names::names().param(&hint);
                while bs.iter().any(|b: &Binder| b.name == name) { name = crate::names::names().param(&format!("{name}'")) }
                let t = self.cx.local_type(x);
                let mode = if code { Mode::Inst } else if self.cx.tag(x) == UNBUNDLED { Mode::Implicit }
                    else if self.is_class(t) && !xs[i + 1..].iter().any(|&y| self.cx.local_type(y) == t) { Mode::Inst } else { Mode::Explicit };
                bs.push(Binder { mode, name, var, ty: if code { self.local_ty(x, true) } else { tys[i] } });
            }
        }
        let extra = self.cx.take(m);
        if self.l.rec.on && !self.l.shut_body && self.cx.shut_names(extra).iter().any(|&c| sealed(c)) { fail!("seal", "a hoist") }
        if self.l.shut_body && self.cx.shut_names(extra).iter().any(|&c| sealed(c)) { self.cx.push(t); return r }
        self.l.sig_extra.push(extra);
        let h = if self.open.is_none() { self.l.o.mk(AN::Ann(result, r)) } else {
            let item = self.l.item;
            let name = crate::rec::hoisted(self, a, &xs, &mut bs).unwrap_or_else(|| base::item_name(item, &format!("aux{}", self.l.aux.len() + 1)));
            let levels = self.levels_over(&xs);
            let f = self.l.o.global(&name, &levels.join(", "));
            let h = self.at_vars(f, &bs);
            self.l.dec.elim.later.push((name.clone(), a, p, s, bs.iter().map(|b| b.var).collect()));
            self.l.aux.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: bs, result, body: Body::Term(r), abbrev: false, instance: false, unfolding: line, mutual: 0 });
            h
        };
        self.l.hoisted.insert((r, p), h);
        h
    }
    fn value_at(&mut self, c: Name, ls: Ls, xs: &[E]) -> E {
        let Some(v) = crate::wf::whole_cases(self, c, ls).or_else(|| self.cx.const_value(c, ls)) else { fail!("axiom", "{}", show(c)) };
        self.cx.beta(v, xs)
    }
    /// The body as terms: the main one, and the code of a type.
    fn body(&mut self, c: Name, ls: Ls, xs: &[E], r: E, res: Res) -> (A, Option<A>) {
        let b = self.value_at(c, ls, xs);
        let b = if boxes() && matches!(res, Res::Proof(_)) && !matches!(decl(c).kind, Kind::Thm(_)) { crate::seal::inside(&mut self.cx, decl(c).module, b, r) } else { b };
        match res {
            Res::Proof(s) if crate::dec::sure_exact(c) => { let s = self.own_shape(s, r); (self.sure(b, r, s), None) }
            Res::Proof(s) => { let s = self.own_shape(s, r); (self.l.in_proof, self.l.split.whole) = (true, Some(b)); let t = self.check_repaired(b, r, s); let t = self.wrap(t); self.l.in_proof = false; (t, None) }
            Res::Former => (self.ty(b), Some(self.code(b))),
            _ => (self.data_arg(b, r), None),
        }
    }
    pub fn result(&mut self, r: E, res: Res) -> A {
        match (res, self.cx.n(r)) {
            (Res::Proof(s), _) => { let s = self.own_shape(s, r); self.form_ty(s, r) }
            (Res::Former, Sort(l)) => { let l = level::alevel(&mut self.cx, l); self.l.o.univ(&l) }
            _ => self.ty(r),
        }
    }
    pub fn body_takes(&mut self, item: ItemId, sig: &Sig) -> (Vec<bool>, Vec<bool>) {
        let cell = TAKES.get(item as usize).filter(|_| matches!(decl(item).kind, Kind::Thm(_)));
        if let Some(r) = cell.and_then(|c| c.get()) { return (**r).clone() }
        let was = self.open.take();
        let r = attempt(|| {
            let _d = crate::cases::Dearly::of(item);
            let (c, ls) = self.own(item);
            let t = self.cx.const_type(c, ls);
            let (xs, r) = self.open_sig(t, sig);
            let mut terms: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
            terms.push(self.result(r, sig.res));
            // The casts of a box are its constructor and field, and need no code. Those of Quiver.Hom take the code of the vertices all the same.
            let bare = boxed(c).is_some_and(|b| b.ty != c && show(b.ty) != "Quiver.Hom");
            if bare || base::valueless(item) && spare(c) { let stated = self.codes_in(&xs, &terms); return (stated.clone(), stated) }
            let (b, code) = match crate::clauses::body(self, item, sig, &xs, true) { Some(b) => (b, None), None => self.body(c, ls, &xs, r, sig.res) };
            terms.push(b);
            let main = self.codes_in(&xs, &terms);
            terms.extend(code);
            (main, self.codes_in(&xs, &terms))
        });
        self.open = was;
        let r = r.unwrap_or_else(|f| std::panic::panic_any(f));
        if let Some(c) = cell { let _ = c.set(Box::new(r.clone())); }
        r
    }
    /// The slots of an item. proofs: theorems' bodies too.
    pub fn translate(&mut self, item: ItemId, proofs: bool) -> Done {
        self.l = State::default();
        self.l.o.levels = crate::names::levels(item);
        self.l.item = item;
        self.cx.begin(200_000_000);
        self.cx.k.minimize = true;
        let mut done = Done::default();
        if base::is_base(item) {
            if sigs::on() || proofs && crate::table::held() { if let Err(f) = attempt(|| self.held(item, &mut done)) { done.fail = Some(f) } }
            return done;
        }
        self.name_binders(item, proofs);
        if let Err(f) = attempt(|| self.slots(item, proofs, &mut done)) { done.fail = Some(f) }
        if done.fail.is_none() { match attempt(|| crate::dec_elim::slots(self, item)) { Ok(s) => done.slots.extend(s), Err(f) => done.fail = Some(f) } }
        if done.fail.is_none() && self.open.is_some() { self.found(&done.slots) }
        for (name, a, p, s, vs) in std::mem::take(&mut self.l.dec.elim.later) {
            if !self.l.aux.iter().chain(&self.l.found).any(|x| x.name == name) { continue }
            self.l.paths.theorem = true;
            self.l.dec.elim.missing = Some(self.l.vars.iter().filter(|(k, v)| k.1 && !vs.contains(v)).map(|x| *x.1).collect());
            let b = crate::rec::whole(self, a, 200_000);
            self.decompile(&name, b, p, s);
            if b != a && !self.l.rterms.contains_key(&name) { self.decompile(&name, a, p, s) }
        }
        for t in std::mem::take(&mut self.l.sig_extra) { let r = self.items_of(t); done.extra_needs.extend(&r); done.sig_needs.extend(r) }
        let (aux, found) = (std::mem::take(&mut self.l.aux), std::mem::take(&mut self.l.found));
        done.slots.splice(0..0, aux.into_iter().chain(found));
        self.l.types.5 = done.slots.iter().filter(|s| s.lean.is_empty()).map(|s| s.name.clone()).collect();
        if proofs && crate::table::held() && crate::table::has(item) { if let Err(f) = attempt(|| self.held(item, &mut done)) { done.fail = Some(f) } }
        crate::inst::mark(self, item, &mut done.slots);
        crate::note::extra(self, item, &mut done.slots);
        done
    }
    /// A long proof of a class in a statement, which no look-up finds, is a lemma. Its name goes by what it states, so a module has it once.
    fn found(&mut self, slots: &[Slot]) {
        let mut todo: Vec<A> = slots.iter().filter(|s| !s.lean.is_empty()).flat_map(|s| s.binders.iter().map(|b| b.ty).chain([s.result])).collect();
        todo.extend(self.l.rec.sigs.values().flat_map(|s| s.0.iter().copied().chain([s.1])));
        todo.sort(); todo.dedup();
        let mut seen = Set::default();
        while let Some(a) = todo.pop() {
            if a == NONE || !seen.insert(a) { continue }
            if let AN::Named(f, Mode::Inst, _, x) = self.l.o.n(a) {
                if let Some(&(e, p, PK::Proof(s), false)) = self.l.sites.args.get(&x) {
                    if self.l.o.tree(x) > 40 && (crate::names::CLOSED.load(std::sync::atomic::Ordering::Relaxed) && crate::table::on() || !crate::inst::is_found(self, x)) {
                        let (m, aux) = (self.cx.mark(), self.l.aux.len());
                        match attempt(|| self.found_lemma(x, e, p, s)) { Ok(h) => { self.l.sites.named.insert(x, h); todo.push(f); continue } Err(_) => { self.cx.drop_to(m); self.l.give_up(aux) } }
                    }
                }
            }
            let n = self.l.o.n(a);
            self.l.o.parts(n, |x| todo.push(x));
        }
        crate::inst::forget(self)
    }
    fn found_lemma(&mut self, r: A, a: E, p: E, s: Sh) -> A {
        let (mut xs, mut todo, mut seen) = (vec![], vec![a, p], Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if let LetLocal(..) = self.cx.n(e) { fail!("let", "a lemma") }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        xs.sort_by_key(|&x| self.cx.level(x));
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        let result = self.form_ty(s, p);
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let codes = self.codes_in(&xs, &[&tys[..], &[result, r]].concat());
        let mut bs: Vec<Binder> = vec![];
        for (i, &x) in xs.iter().enumerate() {
            for code in [false, true] {
                if code && !codes[i] { continue }
                let (var, t) = (self.v(x, code), self.cx.local_type(x));
