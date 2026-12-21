// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instances in the readable layer: slots and calls of projection functions, and which definitions take the mark.
use crate::base;
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{LazyLock, RwLock};

/// A proof is taken from the goal under shut names too.
static PROOFS: LazyLock<RwLock<Set<(String, String)>>> = LazyLock::new(Default::default);
pub fn said_proof(name: &str, binder: &str) -> bool { PROOFS.read().unwrap().contains(&(name.into(), binder.into())) }
/// What a node was made of: a projection at its arguments.
#[derive(Clone, Copy)]
pub enum Site { Data(E, Want, bool), Proof(E, E, Sh) }
#[derive(Default)]
pub struct Sites { pub at: Map<A, Site>, /// This term is to be written as a call.
    pub call: Option<E>, /// No slot may be added.
    pub frozen: bool, /// All that may be open counts as open.
    loose: bool, heads: Vec<E>, /// A proof that stands bare is told too.
    proofs: bool, /// A shut name tells nothing.
    strict: bool, busy: Set<A>, /// The body of the slot.
    root: A, done: Map<A, A>, /// Instance arguments: the term, its type, its kind, whether in a proof.
    pub args: Map<A, (E, E, PK, bool)>, /// The codes of named types.
    pub codes: Map<A, (E, bool)>, looks: Map<A, bool>, plain: Map<A, A>, /// Proofs of classes that are lemmas.
    pub named: Map<A, A>, /// Codes that the slot does not take.
    pub missing: Set<V> }

static PROJS: LazyLock<Map<(Name, u32), Name>> = LazyLock::new(|| crate::items::all_constants().into_iter().filter_map(|c| {
    let p = decl(c).proj?;
    let Kind::Ctor { ind, .. } = decl(p.ctor).kind else { return None };
    Some(((ind, p.index as u32), c))
}).collect());
/// The projection function, where it has a slot.
pub fn projection(s: Name, i: u32) -> Option<Name> { PROJS.get(&(s, i)).copied().filter(|&p| has_slot(p)) }
fn structure(c: Name) -> Name { let Kind::Ctor { ind, .. } = decl(decl(c).proj.unwrap().ctor).kind else { unreachable!() }; ind }
/// The projection function has a slot, or the base has its notation.
pub fn callable(c: Name) -> bool { let s = structure(c); base::all(s).is_empty() || decl(s).class }
pub fn has_slot(item: ItemId) -> bool { base::all(structure(level::item_mask(item).0)).is_empty() }

/// INST.tsv of the base.
static LOCAL: std::sync::OnceLock<Set<Name>> = std::sync::OnceLock::new();
/// Lean marks it, or it is the projection to a parent.
pub fn instance(c: Name) -> bool {
    let d = decl(c);
    if d.instance { return true }
    // what Lean's files make a local instance
    if LOCAL.get().is_some_and(|l| l.contains(&c)) { return true }
    if !d.proj.is_some_and(|p| p.class) { return false }
    let Some(parent) = show(c).rsplit('.').next().unwrap().strip_prefix("to") else { return false };
    env().binders(d.ty).len() == d.proj.unwrap().params + 1 && env().constants(d.ty).iter().any(|&k| decl(k).class && show(k).rsplit('.').next() == Some(parent))
}
static VIAS: std::sync::OnceLock<Map<Name, Vec<Name>>> = std::sync::OnceLock::new();
/// Joins the shortcuts of base/inst, by their classes.
pub fn join(env: &mut Env, dir: &str) {
    let Ok(text) = std::fs::read_to_string(format!("{dir}/TrVia.tsv")) else { return };
    // + or no sign: it gets a slot. ~: no slot, its value is written. =: one of Lean's own
    let names: Vec<(&str, char)> = text.lines().chain(["=RingHomSurjective.ids", "=Nat.instNeZeroSucc", "=UnivLE.self"]).map(|n| match n.strip_prefix(['+', '~', '=']) { Some(x) => (x, n.chars().next().unwrap()), None => (n, '+') }).collect();
    env.join_notes(&format!("{dir}/TrVia.dump"), &names.iter().filter(|n| n.1 != '=').map(|n| (n.0, n.1 == '+')).collect::<Vec<_>>());
    let mut m: Map<Name, Vec<Name>> = Map::default();
    for (n, k) in names {
        let Some(d) = env.ids.get(n).and_then(|&c| env.decls[c as usize].as_mut()) else { continue };
        d.instance = k != '~';
        let (c, ty) = (d.name, d.ty);
        if let Some(k) = env.result_head(ty) { m.entry(k).or_default().push(c) }
    }
    let _ = VIAS.set(m);
}
/// NOINST.tsv of the base and the files in TR_NOINST: names (Lean's or AnTT's) that take no mark.
static NOINST: LazyLock<RwLock<Set<String>>> = LazyLock::new(Default::default);
pub fn load(based: &str) {
    let _ = LOCAL.set(std::fs::read_to_string(format!("{based}/INST.tsv")).unwrap_or_default().lines().filter_map(find).collect());
    let more = std::env::var("TR_NOINST").unwrap_or_default();
    for f in [format!("{based}/NOINST.tsv").as_str()].into_iter().chain(more.split(':')) {
        for l in std::fs::read_to_string(f).unwrap_or_default().lines() { if let Some(n) = l.split('\t').next().filter(|n| !n.is_empty()) { NOINST.write().unwrap().insert(n.into()); } }
    }
}

/// Names that antt takes as instances and finds, though unfit doubts it.
static MARK: LazyLock<Set<&str>> = LazyLock::new(|| include_str!("../base/MARK.txt").lines().collect());
pub fn off(n: &str) -> bool { NOINST.read().unwrap().contains(n) }

impl Tr {
    pub fn made_of(&mut self, a: A, s: Site, written: bool) {
        // An operation of a class with plain arguments is known by its head too, for terms that were made from this one.
        if let Site::Data(e, Want::Val, proof) = s {
            let (f, xs) = self.cx.spine(e);
            let (mut h, mut k) = (a, 0);
            while let AN::App(g, _) = self.l.o.n(h) { h = g; k += 1 }
            if let (Const(c, ls), AN::Proj(..), true) = (self.cx.n(f), self.l.o.n(h), k > 0 && self.open.is_some() && !self.l.sites.at.contains_key(&h)) {
                let p = decl(c).proj.unwrap();
                if p.class && xs.len() == p.params + 1 + k && env().binders(decl(c).ty)[p.params + 1..].iter().all(|b| b.1 == Bi::Explicit) && env().former(decl(c).ty).is_none() && attempt(|| self.use_sig(c, ls).1.least()).is_ok_and(|n| n <= p.params + 1) {
                    let e = self.cx.apps(f, &xs[..=p.params]);
                    self.l.sites.at.insert(h, Site::Data(e, Want::Val, proof));
                }
            }
        }
        if written { self.l.sites.at.insert(a, s); } else { self.l.sites.at.entry(a).or_insert(s); }
    }
    /// e as the application of a projection function.
    pub fn as_function(&mut self, e: E) -> Option<(Name, E)> {
        let (h, xs) = self.cx.spine(e);
        match self.cx.n(h) {
            Const(c, _) => Some((c, e)),
            Proj(s, i, x) => {
                let c = *PROJS.get(&(s, i))?;
                let w = self.cx.quiet(|k| { let t = k.infer(x); k.whnf(t) });
                let (f, ps) = self.cx.spine(w);
                let Const(_, ls) = self.cx.n(f) else { return None };
                let f = self.cx.mk(Const(c, ls));
                Some((c, self.cx.apps(f, &[&ps[..], &[x], &xs[..]].concat())))
            }
            _ => None,
        }
    }
    fn site_fn(&mut self, a: A) -> Option<Name> {
        let (Site::Data(e, ..) | Site::Proof(e, ..)) = *self.l.sites.at.get(&a)?;
        match self.cx.n(self.cx.head(e)) { Const(c, _) => Some(c), Proj(s, i, _) => PROJS.get(&(s, i)).copied(), _ => None }
    }
    /// Its head is a class, behind arrows and reducible definitions.
    pub fn is_class(&mut self, mut t: E) -> bool {
        for _ in 0..20 {
            while let Pi(_, b) = self.cx.n(t) { t = b }
            let (f, xs) = self.cx.spine(t);
            let Const(c, ls) = self.cx.n(f) else { return false };
            let d = decl(c);
            if d.class { return true }
            if d.red != Red::Reducible || !matches!(d.kind, Kind::Def(..)) || d.proj.is_some() { return false }
            let Some(v) = self.cx.const_value(c, ls) else { return false };
            t = v;
            for _ in &xs { let Lam(_, b) = self.cx.n(t) else { return false }; t = b }
        }
        false
    }
    /// The class that an abbreviation stands for. Its record is the abbreviation's form.
    pub fn unalias(&mut self, p: E) -> E {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return p };
        let d = decl(c);
        if d.red != Red::Reducible || !matches!(d.kind, Kind::Def(..)) || d.proj.is_some() || !base::all(c).is_empty() || env().binders(d.ty).len() != xs.len() { return p }
        let v = self.cx.const_value(c, ls).unwrap();
        let q = self.cx.beta(v, &xs);
        let q = self.unalias(q);
        if self.cx.head_const(q).is_some_and(|k| decl(k).class) && self.has_form(q) && self.shows_all(c) { q } else { p }
    }
    /// The class behind an abbreviation that has a record of its own.
    pub fn behind(&mut self, p: E) -> Option<E> {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return None };
        let d = decl(c);
        if d.red != Red::Reducible || !matches!(d.kind, Kind::Def(..)) || d.proj.is_some() || !base::all(c).is_empty() || env().binders(d.ty).len() != xs.len() || self.unalias(p) != p { return None }
        let v = self.cx.const_value(c, ls).unwrap();
        let q = self.cx.beta(v, &xs);
        (self.is_class(q) && self.has_form(q)).then_some(q)
    }
    /// The instance from that class.
    pub fn bridge(&mut self, item: ItemId, p: E, xs: &[E], binders: &[Binder]) -> Option<Slot> {
        let q = self.behind(p)?;
        let rec = self.sh(Shape::Rec);
        let h = self.cx.local(xs.len() as u32 + 1, q, proof_tag(rec));
        let (var, x, ty, result) = (self.v(h, false), self.var(h, false), self.form_ty(rec, q), self.form_ty(rec, p));
        let was = std::mem::replace(&mut self.l.in_proof, true);
        let body = self.coerce(x, rec, q, rec, p);
        self.l.in_proof = was;
        let mut bs: Vec<Binder> = binders.iter().map(|b| Binder { mode: if b.mode == Mode::Explicit { Mode::Implicit } else { b.mode }, ..b.clone() }).collect();
        bs.push(Binder { mode: Mode::Inst, name: "of".into(), var, ty });
        Some(Slot { name: self.name(item, "of"), lean: show(level::item_mask(item).0).into(), kind: "opaque", levels: level::level_params(item), binders: bs, result, body: Body::Term(body), abbrev: false, instance: true, unfolding: vec![], mutual: 0 })
    }
    /// What c stands for tells its arguments, whatever is open.
    fn shows_all(&mut self, c: Name) -> bool {
        static KNOWN: LazyLock<RwLock<Map<Name, bool>>> = LazyLock::new(Default::default);
        if let Some(&r) = KNOWN.read().unwrap().get(&c) { return r }
        let r = self.aside(|t| {
            t.l.sites.loose = true;
            let ls = t.own(c).1;
            let (ty, v) = (t.cx.const_type(c, ls), t.cx.const_value(c, ls).unwrap());
            let xs = t.cx.open_pis(ty, 1, usize::MAX).0;
            let q = t.cx.beta(v, &xs);
            let q = t.unalias(q);
            let bs = env().binders(decl(c).ty);
            t.unclear(&xs, q, &|i| bs[i].1 == Bi::Inst).is_none()
        }).unwrap_or(false);
        KNOWN.write().unwrap().insert(c, r);
        r
    }
    /// An instance does not look up what its type shows.
    pub fn not_sought(&mut self, item: ItemId, s: &mut Sig) {
        let c = level::item_mask(item).0;
        if !instance(c) || !matches!(decl(c).kind, Kind::Thm(_) | Kind::Def(..)) { return }
        let was = std::mem::replace(&mut self.l.sites.loose, true);
        let _ = attempt(|| {
            let ls = self.own(item).1;
            let t = self.cx.const_type(c, ls);
            let (xs, r) = self.cx.open_pis(t, 1, s.params.len());
            let Some((_, plain, insts, _, false)) = self.class_at(r) else { return };
            let mut told = Set::default();
            self.l.sites.proofs = true;
            self.rigid(&plain, xs.len() as u32 + 1, &mut told);
            let mut taken: Set<E> = Set::default();
            self.l.sites.strict = true; taken.extend(&insts); self.rigid(&plain, xs.len() as u32 + 1, &mut taken); self.l.sites.strict = false;
            let (mut parts, mut todo): (Set<E>, Vec<E>) = (Set::default(), plain.clone());
            while let Some(e) = todo.pop() { if parts.insert(e) { self.cx.n(e).map(|x, _| { todo.push(x); x }); } }
            for (i, p) in s.params.iter_mut().enumerate() {
                // shown under a shut name, and about no part of the result, so that a look-up would not follow it
                if p.mode != Mode::Inst || !told.contains(&xs[i]) || taken.contains(&xs[i]) { continue }
                if matches!(p.kind, PK::Proof(_)) { PROOFS.write().unwrap().insert((base::item_name(item, "main"), p.name.clone())); continue }
                let t = self.cx.local_type(xs[i]);
                if self.class_at(t).is_none_or(|k| if k.4 { show(k.0) == "Decidable" } else { !k.1.iter().all(|a| parts.contains(a)) }) { p.mode = Mode::Implicit }
            }
        });
        (self.l.sites.loose, self.l.sites.proofs, self.l.sites.strict) = (was, false, false);
    }
    /// A concrete category is written at a use, since only it tells the types of maps; then it tells their instances and codes too.
    pub fn told_later(&mut self, item: ItemId, s: &mut Sig) {
        static CLASSES: LazyLock<Vec<Name>> = LazyLock::new(|| ["CategoryTheory.ConcreteCategory", "CategoryTheory.HasForget₂"].into_iter().filter_map(find).collect());
        let c = level::item_mask(item).0;
        if matches!(s.res, Res::Proof(_)) || matches!(decl(c).kind, Kind::Ctor { .. } | Kind::Rec(_)) || decl(c).aux_rec || decl(c).no_confusion || decl(c).matcher || !env().constants(decl(c).ty).iter().any(|k| CLASSES.contains(k)) { return }
        let ls = self.own(item).1;
        let t = self.cx.const_type(c, ls);
        let xs = self.cx.open_pis(t, 1, s.params.len()).0;
        for i in (0..xs.len()).rev() {
            let (f, ys) = self.cx.spine(self.cx.local_type(xs[i]));
            let Const(h, l) = self.cx.n(f) else { continue };
            if !CLASSES.contains(&h) || s.params[i].mode != Mode::Inst || !xs.iter().position(|&x| x == ys[2]).is_some_and(|j| s.params[j].mode == Mode::Implicit) { continue }
            let takes = self.use_sig(h, l).1.takes.clone();
            for (n, y) in ys.iter().enumerate().skip(2) {
                let Some(j) = xs.iter().position(|x| x == y) else { continue };
                let p = &mut s.params[j];
                if p.mode == Mode::Inst && !self.cx.is(self.cx.local_type(*y), "CategoryTheory.Category") { p.mode = Mode::Implicit }
                if takes[n] && p.mode == Mode::Implicit { p.code_mode = Mode::Implicit }
            }
        }
    }
    /// The locals that stand where an instance is wanted.
    fn as_instances(&mut self, ts: &[E]) -> Map<E, u32> {
        let (mut r, mut seen, mut todo): (Map<E, u32>, _, _) = (Map::default(), Set::default(), ts.to_vec());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            let (f, xs) = self.cx.spine(e);
            if let Const(c, _) = self.cx.n(f) {
                for (b, &x) in env().binders(decl(c).ty).iter().zip(&xs) { if b.1 == Bi::Inst { let h = self.cx.head(x); if let Local(..) = self.cx.n(h) { *r.entry(h).or_default() += 1 } } }
            } else if !matches!(self.cx.n(f), Local(..)) { self.cx.n(f).map(|x, _| { todo.push(x); x }); }
            todo.extend(xs);
        }
        r
    }
    /// The implicit binders that Lean takes for local instances: of a class, the last of their type, and used as such.
    pub fn local_instances(&mut self, c: Name, bs: &[(Name, Bi)], xs: &[E], r: E) -> Vec<bool> {
        let d = decl(c);
        let mut v = vec![false; xs.len()];
        if crate::note::row(c).is_some() || env().casts.contains(&c) && !show(c).contains(".cast_") || d.matcher || d.aux_rec || d.no_confusion || !matches!(d.kind, Kind::Thm(_) | Kind::Def(..) | Kind::Opaque(_) | Kind::Axiom) { return v }
        let tys: Vec<E> = xs.iter().map(|&x| self.cx.local_type(x)).collect();
        for i in 0..xs.len() {
            v[i] = matches!(bs[i].1, Bi::Implicit | Bi::Strict) && self.is_class(tys[i]) && !(0..xs.len()).any(|k| k != i && tys[k] == tys[i] && (bs[k].1 == Bi::Inst || k > i && bs[k].1 != Bi::Explicit));
        }
        if v.contains(&true) && d.proj.is_none() {
            let used = self.as_instances(&[&tys[..], &[r]].concat());
            let mut end = r;
            while self.cx.is(end, "Iff") { end = self.cx.spine(end).1[0] }
            let ends = if ["Eq", "HEq", "Ne", "LE.le", "LT.lt"].iter().any(|h| self.cx.is(end, h)) { self.cx.spine(end).1 } else { vec![] };
            // alone among those of its type; a σ-algebra may stand beside one that is used less
            let n = |i: usize| used.get(&xs[i]).copied().unwrap_or(0);
            let sigma = matches!(d.kind, Kind::Def(..) | Kind::Opaque(_)) && !instance(c) && !self.cx.is_prop(r);
            for i in 0..xs.len() {
                let most = (0..xs.len()).filter(|&k| k != i && tys[k] == tys[i]).map(n).max().unwrap_or(0);
                // what has many instances is read off the goal
                if v[i] && self.class_at(tys[i]).is_some_and(|k| matches!(show(k.0), "Decidable" | "Fintype" | "Invertible")) { v[i] = false }
                // a definition reads its σ-algebra off a later explicit argument, as in Lean
                if v[i] && sigma && self.cx.is(tys[i], "MeasurableSpace") && (i + 1..xs.len()).any(|k| bs[k].1 == Bi::Explicit && { let (f, ys) = self.cx.spine(tys[k]); matches!(self.cx.n(f), Const(h, _) if matches!(decl(h).kind, Kind::Ind(_))) && ys.contains(&xs[i]) }) { v[i] = false }
                v[i] &= n(i) > 0 && !ends.iter().rev().take(2).any(|&e| e == xs[i]) && (most == 0 || most < n(i) && self.cx.is(tys[i], "MeasurableSpace"))
            }
        }
        v
    }

    // Marks
    fn is_open(&mut self, c: Name, ls: Ls) -> bool {
        if !matches!(decl(c).kind, Kind::Def(..)) { return false }
        let i = level::resolve(&mut self.cx, c, ls).item;
        if let Some(row) = base::row(i, "main") { return row.open == "abbrev" && decl(c).proj.is_some() }
        crate::decl::open_by_mark(c) || if self.l.sites.loose { !sealed(c) || env().late.contains(&c) } else { self.open.is_some_and(|o| o.contains(&i)) }
    }
    /// The head as a signature sees it.
    pub fn open_whnf(&mut self, mut t: E) -> E {
        for _ in 0..200 {
            t = self.cx.whnf_core(t);
            let (f, xs) = self.cx.spine(t);
            match self.cx.n(f) {
                Const(c, ls) if self.is_open(c, ls) => { let v = self.cx.const_value(c, ls).unwrap(); t = self.cx.beta(v, &xs) }
                Proj(s, i, x) => {
                    let w = self.open_whnf(x);
                    if w == x { break }
                    let p = self.cx.mk(Proj(s, i, w));
                    let u = self.cx.apps(p, &xs);
                    let r = self.cx.whnf_core(u);
                    if r == u { return u }
                    t = r
                }
                _ => break,
            }
        }
        t
    }
    /// The head is a variable, or waits for one; and one of those below the level stands in it.
    fn flexible(&mut self, t: E, below: u32) -> bool {
        let (f, xs) = self.cx.spine(t);
        let waits = match self.cx.n(f) {
            Local(..) => true,
            Proj(_, _, x) => self.flexible(x, u32::MAX),
            Const(c, ls) => match &decl(c).kind {
                Kind::Rec(r) => xs.get(r.major()).is_some_and(|&m| { let m = self.open_whnf(m); self.flexible(m, u32::MAX) }),
                _ => self.computes(c, ls) && self.successor(t).is_none(),
            },
            _ => false,
        };
        if !waits || below == u32::MAX { return waits }
        let (mut todo, mut seen) = (vec![t], Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if let Local(l, ..) = self.cx.n(e) { if l < below { return true } } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        false
    }
    /// A function of the base that unfolds.
    pub fn computes(&mut self, c: Name, ls: Ls) -> bool {
        if base::all(c).is_empty() || matches!(decl(c).kind, Kind::Ctor { .. } | Kind::Ind(_)) { return false }
        let i = level::resolve(&mut self.cx, c, ls).item;
        base::row(i, "main").is_some_and(|r| r.open == "abbrev") && self.sig(i).res == Res::Data
    }
    /// n, of n + a numeral.
    pub fn successor(&mut self, t: E) -> Option<E> {
        let xs = self.cx.spine(t).1;
        if !self.cx.is(t, "Nat.add") || xs.len() != 2 { return None }
        let k = self.open_whnf(xs[1]);
        matches!(self.cx.n(k), Nat(_)).then_some(xs[0])
    }
    /// The locals below the floor that a match with the terms tells; the nearest first.
    fn rigid(&mut self, ts: &[E], floor: u32, r: &mut Set<E>) {
        let (mut todo, mut seen): (std::collections::VecDeque<E>, Set<E>) = (ts.iter().copied().collect(), Set::default());
        while let Some(t) = todo.pop_front() {
            if seen.len() > 1500 { return }
            if self.cx.level(t) == 0 || !seen.insert(t) || self.cx.is_proof(t) && !(self.l.sites.proofs && matches!(self.cx.n(t), Local(..))) { continue }
            let t = self.open_whnf(t);
            let (f, xs) = self.cx.spine(t);
            match self.cx.n(f) {
                Local(l, ..) if l >= floor => todo.extend(xs),
                Local(..) => if xs.iter().all(|&x| matches!(self.cx.n(x), Local(l, ..) if l >= floor)) { r.insert(f); },
                Pi(a, b) | Lam(a, b) => {
                    if let Pi(..) = self.cx.n(f) { todo.push_back(a) }
                    let l = self.cx.above(&[t]).max(floor);
                    let x = self.cx.local(l, a, 0);
                    todo.push_back(self.cx.inst(b, &[x]));
                }
                Const(c, ls) if self.computes(c, ls) => todo.extend(self.successor(t)),
                Const(c, _) if !matches!(decl(c).kind, Kind::Rec(_)) => if !self.l.sites.strict || matches!(decl(c).kind, Kind::Ind(_) | Kind::Ctor { .. }) { todo.extend(xs) },
                _ => {}
            }
        }
    }
    /// A class at its arguments: those that are no instances, the instances, those whose code is taken, and whether it stood behind a Π.
    fn class_at(&mut self, mut t: E) -> Option<(Name, Vec<E>, Vec<E>, Vec<E>, bool)> {
        let mut bound = false;
        loop {
            t = self.as_type(t);
            let Pi(a, b) = self.cx.n(t) else { break };
            let l = self.cx.above(&[t]);
            let x = self.cx.local(l, a, 0);
            t = self.cx.inst(b, &[x]);
            bound = true;
        }
        let (f, args) = self.cx.spine(t);
        let Const(k, ls) = self.cx.n(f) else { return None };
        let s = self.use_sig(k, ls).1;
        let (mut plain, mut insts, mut coded) = (vec![], vec![], vec![]);
        for (i, a) in args.into_iter().enumerate() {
            let a = self.open_whnf(a);
            if s.takes.get(i) == Some(&true) { coded.push(a) }
            if s.params.get(i).is_some_and(|p| p.mode == Mode::Inst) { insts.push(a) } else { plain.push(a) }
        }
        Some((k, plain, insts, coded, bound))
    }
    /// Why the part of the item takes no mark.
    fn unfit(&mut self, item: ItemId, coded: bool) -> Option<&'static str> {
        let (c, ls) = self.own(item);
        let sig = self.sig(item);
        let t = self.cx.const_type(c, ls);
        let (mut xs, mut r) = self.cx.open_pis(t, 1, sig.params.len());
        let inst = |i: usize| sig.params.get(i).is_some_and(|p| p.mode == Mode::Inst);
        if coded {
            let f = self.cx.mk(Const(c, ls));
            let e = self.cx.apps(f, &xs);
            // no look-up finds the codes of a bundle's family
            if self.is_open(c, ls) { let w = self.open_whnf(e); return (!self.cx.is(w, "CategoryTheory.Bundled") || !xs.is_empty()).then_some("open type") }
            if let Kind::Ind(_) = decl(c).kind { return None }
            r = self.open_whnf(e);
            if self.flexible(r, u32::MAX) { return Some("synonym") }
            self.l.sites.proofs = true;
            return self.untold(&xs, &[r], &inst).or_else(|| self.hidden_level(c, ls, &xs, r, &inst));
        }
        loop {
            r = self.as_type(r);
            let Pi(a, b) = self.cx.n(r) else { break };
            let l = self.cx.above(&[r, *xs.last().unwrap_or(&r)]);
            let x = self.cx.local(l, a, 0);
            xs.push(x);
            r = self.cx.inst(b, &[x]);
        }
        if self.cx.head_const(r).is_none() { return Some("argument") }
        if !self.is_class(r) { return Some("class") }
        if let Res::Proof(mut s) = sig.res { while let Shape::Pi(_, b) = self.shape(s) { s = b } if self.shape(s) != Shape::Rec && !self.cx.is(r, "Nonempty") { return Some("form") } }
        self.l.sites.proofs = true;
        let why = self.unclear(&xs, r, &inst).or_else(|| self.hidden_level(c, ls, &xs, r, &inst));
        why
    }
    /// A level of c that neither the result nor the type of a plain argument shows.
    fn hidden_level(&mut self, c: Name, ls: Ls, xs: &[E], r: E, inst: &dyn Fn(usize) -> bool) -> Option<&'static str> {
        let mut todo: Vec<E> = (0..xs.len()).filter(|&i| !inst(i)).map(|i| self.cx.local_type(xs[i])).chain([r]).collect();
        let (mut shown, mut seen): (Set<Name>, Set<E>) = Default::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue }
            let here = match self.cx.n(e) { Const(_, l) => self.cx.ls(l), Sort(l) => vec![l], n => { n.map(|x, _| { todo.push(x); x }); continue } };
            for mut l in here { while let LN::Succ(k) = self.cx.ln(l) { l = k } if let LN::Param(u) = self.cx.ln(l) { shown.insert(u); } }
        }
        decl(c).levels.iter().zip(self.cx.ls(ls)).any(|(u, l)| !self.cx.is_zero(l) && !shown.contains(u)).then_some("level")
    }
    /// The type that stands for t: a proposition's record is not unfolded.
    pub fn as_type(&mut self, t: E) -> E { if self.has_form(t) { self.unalias(t) } else { self.open_whnf(t) } }
    /// Why a match with the class r at its arguments does not serve.
    fn unclear(&mut self, xs: &[E], r: E, inst: &dyn Fn(usize) -> bool) -> Option<&'static str> {
        let (f, args) = self.cx.spine(r);
