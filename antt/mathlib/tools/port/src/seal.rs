// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! tr seal DUMP OUT BASE: casts where a signature or an open body needs a sealed definition to unfold, as a file for TR_SEAL.
//! The first round (TR_WRAPS) declares D.wrap and D.unwrap for each sealed type D. A later round puts them in, and D.cast_H where they do not serve:
//! each declaration anew, over what the round before made of the others, until two rounds agree.
use crate::env::*;
use crate::kernel::*;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::Mutex;

struct New { open: bool, id: Name, name: String, levels: Vec<Name>, ty: Vec<[u32; 2]>, val: Vec<[u32; 2]> }
/// The definitions that alone make a deep cast needed: no head and no type among them.
/// Each with the declaration that has the cast. Only base/LOOSE.txt unseals a library's definitions; OUT.cand lists the candidates for it.
static LOOSE: Mutex<Vec<(Name, Name)>> = Mutex::new(vec![]);
static NEW: Mutex<Vec<(u64, New)>> = Mutex::new(vec![]);
/// The casts that were named before (TR_CASTS) get the same names again.
static GIVEN: std::sync::LazyLock<Set<String>> = std::sync::LazyLock::new(|| std::env::var("TR_CASTS").ok().and_then(|f| std::fs::read_to_string(f).ok()).unwrap_or_default().lines().filter_map(|l| l.split('\t').next()).map(String::from).collect());
#[derive(Default)]
struct S { /** it enters proofs, and declares nothing */ inside: bool, /** only boxed types are cast */ only: bool, /** all shut types are cast, by what stands before this module */ wide: Option<u32>, naming: bool, inf2: Map<E, (E, u32)>, chk2: Map<(E, E), (E, u32)>, bare: bool, cx: Cx, inf: Map<E, (E, u32)>, chk: Map<(E, E), (E, u32)>, casts: u32, deep: u32, at: Name }
type Bs = Vec<(Name, Bi)>;
/// Bodies that take the function of a bundled map as its field, so that two roads to one instance meet.
const BARE: &str = "GroupSeminorm.toSeminormedGroup AddGroupSeminorm.toSeminormedAddGroup AbsoluteValue.toNormedRing AbsoluteValue.toNormedField Inner.rclikeToReal";

fn part(c: Name, s: &str) -> Option<Name> { find(&format!("{}.{s}", show(c))).filter(|&k| env().casts.contains(&k)) }
impl S {
    fn forget(&mut self) { self.inf.clear(); self.chk.clear(); self.inf2.clear(); self.chk2.clear() }
    fn mode(&self) -> u8 { if self.only { SOFT } else { SOFT | LESS } }
    fn open<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { let m = self.mode(); self.cx.quiet(|c| c.in_mode(m, f)) }
    fn unboxes(&mut self, a: E, b: E) -> bool { boxes() && { let m = self.cx.mark(); self.cx.defeq(a, b); let t = self.cx.take(m); self.cx.unboxes(t) } }
    fn whnf(&mut self, t: E) -> E { self.open(|c| c.whnf(t)) }
    fn same(&mut self, a: E, b: E) -> bool { let m = self.mode(); a == b || self.cx.quiet(|c| c.bounded(2_000_000, |c| c.in_mode(m, |c| c.deq(a, b)))) == Some(true) }
    /// Lean finds them equal, and not without a sealed definition.
    fn needs(&mut self, a: E, b: E) -> bool {
        if a == b { return false }
        let m = self.cx.mark();
        if !self.cx.defeq(a, b) { return false }
        let t = self.cx.take(m);
        if self.only { return self.cx.unboxes(t) }
        if self.wide.is_some() { return self.cx.shut_names(t).iter().any(|&c| shut_type(c)) && !self.same(a, b) }
        self.cx.shut_names(t).iter().any(|&c| sealed(c)) && !self.same(a, b)
    }
    fn fresh(&mut self, ty: E, es: &[E]) -> E { let l = self.cx.above(es).max(self.cx.level(ty) + 1); self.cx.local(l, ty, 0) }
    fn close(&mut self, old: E, lam: bool, x: E, b: E) -> E {
        let (t, b) = (self.cx.local_type(x), self.cx.abstr(b, &[x]));
        self.cx.remk(old, if lam { Lam(t, b) } else { Pi(t, b) })
    }
    /// w has a sealed type at its head: the cast's head at the parameters, and what w unfolds to.
    fn step(&mut self, w: E, which: &str) -> Option<(E, E)> {
        let (h, xs) = self.cx.spine(w);
        let Const(c, ls) = self.cx.n(h) else { return None };
        if if self.only { boxed(c).is_none() } else { self.inside && self.wide.is_none() && show(c) != "Quiver.Hom" } { return None }
        let k = part(c, which)?;
        if env().binders(decl(k).ty).len() < xs.len() + 1 || env().binders(decl(c).ty).len() != xs.len() { return None }
        let f = self.cx.mk(Const(k, ls));
        let f = self.cx.apps(f, &xs);
        let t = self.cx.infer(f);
        let Pi(a, b) = self.cx.n(t) else { return None };
        Some((f, if which == "wrap" { a } else { b }))
    }
    fn chain(&mut self, t: E, which: &str) -> Vec<(E, E)> {
        let mut r = vec![(0, t)];
        while r.len() < 6 { let w = self.whnf(r.last().unwrap().1); let Some(s) = self.step(w, which) else { break }; r.push(s) }
        r
    }
    /// f : t, cast until the head of its type is as wanted.
    fn expose(&mut self, mut f: E, t: E, ok: impl Fn(&Cx, E) -> bool) -> (E, E) {
        if ok(&self.cx, t) { return (f, t) }
        let ch = self.chain(t, "unwrap");
        for i in 0..ch.len() {
            let w = self.whnf(ch[i].1);
            if !ok(&self.cx, w) { continue }
            for s in &ch[1..=i] { f = self.cx.app(s.0, f); self.casts += 1 }
            return (f, w);
        }
        let m = self.cx.mark();
        let w = self.cx.whnf(t);
        let tr = self.cx.take(m);
        if !self.cx.shut_names(tr).iter().any(|&c| if self.wide.is_some() { shut_type(c) } else { sealed(c) }) || self.only && !self.cx.unboxes(tr) { return (f, w) }
        (self.deep(f, t, w), w)
    }
    /// The type of an inductive family, with its indices written out where a sealed type hides them.
    fn arity(&mut self, t: E) -> E {
        let (mut xs, mut r) = self.cx.open_pis(t, 1, usize::MAX);
        let w = self.whnf(r);
        if matches!(self.cx.n(w), Pi(..) | Sort(_)) { return t }
        loop {
            r = self.cx.quiet(|c| c.whnf(r));
            let Pi(a, b) = self.cx.n(r) else { break };
            xs.push(self.cx.local(xs.len() as u32 + 1, a, 0));
            r = self.cx.inst(b, &xs[xs.len() - 1..]);
        }
        self.cx.bind(Pi, &xs, r)
    }
    /// The type of a constructor, over the parameters as its type has them, where the two differ by a sealed type.
    fn uniform(&mut self, t: E, ind: Name, ls: Ls, params: usize) -> E {
        let u = self.cx.const_type(ind, ls);
        let (xs, _) = self.cx.open_pis(u, 1, params);
        let (mut r, mut other) = (t, false);
        for i in 0..xs.len() {
            let Pi(a, b) = self.cx.n(r) else { return t };
            let (a, own) = (self.cx.inst(a, &xs[..i]), self.cx.local_type(xs[i]));
            other |= self.needs(own, a);
            r = b
        }
        if !other { return t }
        let r = self.cx.inst(r, &xs);
        self.cx.bind(Pi, &xs, r)
    }
    fn ty(&mut self, a: E) -> E { let a = self.inf(a); let t = self.cx.infer(a); self.expose(a, t, |c, w| matches!(c.n(w), Sort(_))).0 }
    fn inf(&mut self, e: E) -> E {
        if !matches!(self.cx.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if let Some(&(r, n)) = self.inf.get(&e) { self.casts += n; return r }
        deep();
        let was = self.casts;
        let r = if !self.inside && self.cx.is_proof(e) { e } else { match self.cx.n(e) {
            Let(a, v, b) if self.inside && self.cx.is_prop(a) => self.have(e, a, v, b, None),
            Pi(a, b) | Lam(a, b) => {
                let lam = matches!(self.cx.n(e), Lam(..));
                let a = self.ty(a);
                let x = self.fresh(a, &[e]);
                let b = self.cx.inst(b, &[x]);
                let b = if lam { self.inf(b) } else { self.ty(b) };
                self.close(e, lam, x, b)
            }
            Let(_, v, b) => { let b = self.cx.inst(b, &[v]); self.inf(b) }
            Proj(s, i, x) => {
                let x = self.inf(x);
                let x = if self.cx.is_proof(x) { x } else { let t = self.cx.infer(x); self.expose(x, t, |c, w| c.head_const(w) == Some(s)).0 };
                self.cx.mk(Proj(s, i, x))
            }
            _ => {
                let (h, xs) = self.cx.spine(e);
                match self.cx.n(h) {
                    Lam(a, _) if !(self.inside && self.cx.is_prop(a)) => { let r = self.cx.beta(h, if self.inside { &xs[..1] } else { &xs }); let r = self.cx.apps(r, if self.inside { &xs[1..] } else { &[] }); self.inf(r) }
                    Const(c, _) if self.bare && self.barer(c, &xs).is_some() => { let r = self.barer(c, &xs).unwrap(); self.casts += 1; self.inf(r) }
                    Let(a, v, b) if !(self.inside && self.cx.is_prop(a)) => { let b = self.cx.inst(b, &[v]); let r = self.cx.beta(b, &xs); self.inf(r) }
                    Const(k, _) if self.left_type(k, &xs).is_some() => { let t = self.left_type(k, &xs).unwrap(); let ys = [t, self.inf(xs[1]), self.chk(xs[2], t)]; self.casts += 1; self.cx.apps(h, &ys) }
                    Const(k, _) if self.collapse(k, &xs).is_some() => { let ys = self.collapse(k, &xs).unwrap(); let r = self.cx.apps(h, &ys); self.casts += 1; self.inf(r) }
                    _ => {
                        let mut f = self.inf(h);
                        let (mut t, mut done) = (self.cx.infer(f), vec![]);
                        for x in xs {
                            if !matches!(self.cx.n(t), Pi(..)) {
                                t = self.cx.inst(t, &done); done.clear();
                                (f, t) = self.expose(f, t, |c, w| matches!(c.n(w), Pi(..)));
                            }
                            let Pi(d, b) = self.cx.n(t) else { crate::fail!("seal", "no function") };
                            let d = self.cx.inst(d, &done);
                            let y = self.chk(x, d);
                            f = self.cx.app(f, y); done.push(y); t = b
                        }
                        f
                    }
                }
            }
        } };
        let r = if self.casts == was { e } else { r };
        self.inf.insert(e, (r, (self.casts > was) as u32));
        r
    }
    fn have(&mut self, e: E, a: E, v: E, b: E, want: Option<E>) -> E {
        let a = self.ty(a);
        let (v, x) = (self.chk(v, a), self.fresh(a, &[e, want.unwrap_or(e)]));
        let b = self.cx.inst(b, &[x]);
        let b = match want { Some(w) => self.chk(b, w), None => self.inf(b) };
        let b = self.cx.abstr(b, &[x]);
        self.cx.remk(e, Let(a, v, b))
    }
    /// The function of a bundled map, or the set of a subobject, at an instance that is known.
    fn barer(&mut self, c: Name, xs: &[E]) -> Option<E> {
        let at = match show(c) { "DFunLike.coe" => 3, "SetLike.coe" => 2, _ => return None };
        let i = *xs.get(at).filter(|_| xs.len() > at + 1)?;
        let f = self.open(|c| c.reduce_proj(0, i, false))?;
        Some(self.cx.beta(f, &xs[at + 1..]))
    }
    /// The type of an equation's left side, if it or the written type is a box other than Quiver.Hom, or the written type is arrows over one, and the two are equal only through a shut definition. The equation moves there, so its left side has no cast.
    fn left_type(&mut self, k: Name, xs: &[E]) -> Option<E> {
        if self.inside || xs.len() != 3 || !boxes() || show(k) != "Eq" || self.cx.is_proof(xs[1]) { return None }
        let (want, a) = (self.ty(xs[0]), self.inf(xs[1]));
        let t = self.cx.infer(a);
        // the type, or the type of the ends of an arrow
        let [(p, x), (q, y)] = [want, t].map(|e| { let w = self.whnf(e); let (h, ys) = self.cx.spine(w); match self.cx.n(h) { Const(c, _) if show(c) == "Quiver.Hom" && !ys.is_empty() => (true, self.whnf(ys[0])), _ => (false, w) } });
        let [written, left] = [x, y].map(|e| self.cx.head_const(e).is_some_and(|c| boxed(c).is_some_and(|b| b.ty == c) && show(c) != "Quiver.Hom"));
        // an equation of arrows moves only if the written type has boxed ends
        (p == q && (written || left && !p) && self.needs(t, want)).then_some(t)
    }
    /// A field that is given as the head of that field at another instance is that instance's field.
    fn collapse(&mut self, k: Name, xs: &[E]) -> Option<Vec<E>> {
        let Kind::Ctor { ind, params, fields, .. } = decl(k).kind else { return None };
        if xs.len() != params + fields || !decl(ind).class || !env().heads.iter().any(|&h| show(h).rsplit_once('.').unwrap().0 == show(ind)) { return None }
        let Kind::Ind(Ind { fields: Some(labels), .. }) = &decl(ind).kind else { return None };
        let mut ys = xs.to_vec();
        for i in 0..fields {
            let (mut b, mut n) = (xs[params + i], 0);
            while let Lam(_, r) = self.cx.n(b) { b = r; n += 1 }
            let (h, zs) = self.cx.spine(b);
            let Const(c, _) = self.cx.n(h) else { continue };
            if !env().heads.contains(&c) || show(c) != format!("{}.{}", show(ind), show(labels[i])) || zs.len() != params + 1 + n { continue }
            if (0..n).any(|j| self.cx.n(zs[params + 1 + j]) != Var((n - 1 - j) as u32)) || zs[..=params].iter().any(|&z| self.cx.loose(z) > 0) { continue }
            if (0..params).all(|j| self.same(zs[j], xs[j])) { ys[params + i] = self.cx.mk(Proj(ind, i as u32, zs[params])) }
        }
        (ys != xs).then_some(ys)
    }
    fn chk(&mut self, e: E, want: E) -> E {
        if let Some(&(r, n)) = self.chk.get(&(e, want)) { self.casts += n; return r }
        let was = self.casts;
        let r = self.chk_new(e, want);
        let r = if self.casts == was { e } else { r };
        self.chk.insert((e, want), (r, (self.casts > was) as u32));
        r
    }
    fn chk_new(&mut self, e: E, want: E) -> E {
        let proof = self.cx.is_proof(e);
        if proof && !self.inside {
            if !boxes() { return e }
            // before the rounds agree, a proof may meet terms with no casts, at a high price
            let (limit, m, casts) = (self.cx.k.limit, self.cx.mark(), self.casts);
            self.cx.k.limit = limit.min(self.cx.k.steps + if std::env::var_os("TR_NAMED").is_some() { 40_000_000 } else { 2_000_000 });
            let r = self.within(|s| attempt(|| s.chk(e, want)).unwrap_or(e));
            (self.cx.k.limit, self.cx.k.mode) = (limit, 0);
            self.cx.drop_to(m);
            if r == e { self.casts = casts }
            return r;
        }
        if let Let(a, v, b) = self.cx.n(e) { if self.inside && self.cx.is_prop(a) { return self.have(e, a, v, b, Some(want)) } let b = self.cx.inst(b, &[v]); return self.chk(b, want) }
        if let Lam(a, b) = self.cx.n(e) {
            let w = if let Pi(..) = self.cx.n(want) { want } else { self.whnf(want) };
            if let Pi(a2, b2) = self.cx.n(w) {
                let a = self.ty(a);
                let other = !(self.inside && !self.only && self.cx.is_prop(a)) && self.needs(a2, a);
                let x = self.fresh(if other { a2 } else { a }, &[e, w]);
                let y = if other { self.casts += 1; self.cast(x, a2, a, 5) } else { x };
                let (b, b2) = (self.cx.inst(b, &[y]), self.cx.inst(b2, &[x]));
                let b = self.chk(b, b2);
                return self.close(e, true, x, b);
            }
            if let Some((f, u)) = self.step(w, "wrap") { let r = self.chk(e, u); self.casts += 1; return self.cx.app(f, r) }
        }
        let r = self.inf(e);
        if proof && !self.only { return r }
        let t = self.cx.infer(r);
        if proof { return self.proof_cast(r, t, want, 12) }
        if !self.needs(t, want) { return r }
        self.cast(r, t, want, 5)
    }
    fn along(&mut self, mut a: E, outs: &[(E, E)]) -> E { for s in outs { a = self.cx.app(s.0, a); self.casts += 1 } a }
    fn back(&mut self, mut a: E, ins: &[(E, E)]) -> E { for s in ins.iter().rev() { a = self.cx.app(s.0, a); self.casts += 1 } a }
    /// a : from, where to is wanted.
    fn cast(&mut self, a: E, from: E, to: E, fuel: u32) -> E {
        if boxes() && self.cx.is_prop(to) { return self.within(|s| s.proof_cast(a, from, to, 12)) }
        if self.same(from, to) || self.cx.is_prop(to) { return a }
        let (fs, ts) = (self.chain(from, "unwrap"), self.chain(to, "wrap"));
        let mut pairs: Vec<(usize, usize)> = (0..fs.len()).flat_map(|i| (0..ts.len()).map(move |j| (i, j))).collect();
        pairs.sort_by_key(|p| p.0 + p.1);
        for &(i, j) in &pairs[1..] { if self.same(fs[i].1, ts[j].1) { let a = self.along(a, &fs[1..=i]); return self.back(a, &ts[1..=j]) } }
        if fuel > 0 { for &(i, j) in &pairs {
            let (f, t) = (self.whnf(fs[i].1), self.whnf(ts[j].1));
            if let (Pi(d, b), Pi(d2, b2)) = (self.cx.n(f), self.cx.n(t)) {
                let a = self.along(a, &fs[1..=i]);
                let x = self.fresh(d2, &[a, f, t]);
                let y = self.cast(x, d2, d, fuel - 1);
                let (b, b2, r) = (self.cx.inst(b, &[y]), self.cx.inst(b2, &[x]), self.cx.beta(a, &[y]));
                let r = self.cast(r, b, b2, fuel - 1);
                let named = self.cx.binder.get(&t).copied();
                let (bt, body) = (self.cx.local_type(x), self.cx.abstr(r, &[x]));
                let r = self.cx.mk(Lam(bt, body));
                if let Some(n) = named { self.cx.binder.entry(r).or_insert(n); }
                self.casts += 1;
                return self.back(r, &ts[1..=j]);
            }
            let ((h, _), (g, ps)) = (self.cx.spine(f), self.cx.spine(t));
            let (Const(s, _), Const(s2, ls)) = (self.cx.n(h), self.cx.n(g)) else { continue };
            let Kind::Ind(ind) = &decl(s).kind else { continue };
            if s != s2 { continue }
            let (k, xs) = self.cx.spine(a);
            let built = match self.cx.n(k) { Const(k, _) if i == 0 => matches!(decl(k).kind, Kind::Ctor { ind: x, params, fields, .. } if x == s && xs.len() == params + fields && ind.indices == 0).then_some(k), _ => None };
            let eta = ind.structure_like() && ci(s).eta && (decl(s).class || show(s) == "Subtype" || show(s) == "Prod" || self.unboxes(from, to));
            let Some(k) = built.or(eta.then(|| ind.ctors[0])) else { continue };
            let whole = self.along(a, &fs[1..=i]);
            if let (Some(_), None, true) = (self.wide, built, decl(s).class && show(s) != "Decidable") {
                let r = self.declared(whole, fs[i].1, ts[j].1, true);
                return if r == whole { a } else { self.back(r, &ts[1..=j]) };
            }
            if self.inside && !self.only && self.wide.is_none() && built.is_none() { continue }
            // once the rounds agree (TR_NAMED), an outermost structure is named too
            let outer = !decl(s).class && !matches!(show(s), "Subtype" | "Prod") && !self.only && !self.naming && std::env::var_os("TR_NAMED").is_some();
            let named = built.is_none() && (outer || decl(s).class && show(s) != "Decidable") && !self.inside;
            let naming = self.naming;
            self.naming |= named;
            let a = if named { self.fresh(fs[i].1, &[fs[i].1, ts[j].1]) } else { whole };
            let (mut u, mut ys) = (self.cx.const_type(k, ls), ps.clone());
            for _ in 0..ps.len() { let Pi(_, b) = self.cx.n(u) else { unreachable!() }; u = b }
            while let Pi(d, b) = self.cx.n(u) {
                let (d, n) = (self.cx.inst(d, &ys), ys.len());
                let y = if built.is_some() { self.chk(xs[n], d) } else {
                    let at = (n - ps.len()) as u32;
                    let (p, pt) = (self.cx.mk(Proj(s, at, a)), self.cx.field_type(f, at, a));
                    self.cast(p, pt, d, if decl(s).class { fuel } else { fuel - 1 })
                };
                ys.push(y); u = b
            }
            self.naming = naming;
            let k = self.cx.mk(Const(k, ls));
            let mut r = self.cx.apps(k, &ys);
            if named { r = self.declare(whole, fs[i].1, ts[j].1, Some((a, r))) }
            self.casts += 1;
            return self.back(r, &ts[1..=j]);
        } }
        self.deep(a, from, to)
    }
    /// In a proof.
    fn within(&mut self, f: impl FnOnce(&mut S) -> E) -> E {
        if self.inside { return f(self) }
