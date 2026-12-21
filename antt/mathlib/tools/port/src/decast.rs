// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes casts out of the bodies of definitions, where Lean's K makes them idle: a cast whose two ends convert, and a case analysis
//! on a variable of an indexed family, at indices that are variables or constructors on variables, through equations. The new body converts with the old at constructors.
use crate::env::*;
use crate::kernel::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;
use std::sync::OnceLock;

/// The places of the two ends and of what is cast, and the number of arguments.
const CASTS: [(&str, usize, usize, usize, usize); 7] = [("Eq.rec", 1, 4, 3, 6), ("Eq.ndrec", 1, 4, 3, 6), ("Eq.recOn", 1, 3, 5, 6), ("Eq.casesOn", 1, 3, 5, 6),
    ("cast", 0, 1, 3, 4), ("Eq.mp", 0, 1, 3, 4), ("Eq.mpr", 0, 1, 3, 4)];
/// A proof of Mathlib's repeats the body of this.
const KEEP: &str = "SimpleGraph.ConnectedComponent.walk_toSimpleGraph._unary";
static CHANGED: std::sync::Mutex<Vec<(Name, &str)>> = std::sync::Mutex::new(vec![]);
/// The declarations changed so far, a line each: name, module, what.
pub fn changed() -> String {
    let mut v = CHANGED.lock().unwrap().clone();
    v.sort(); v.dedup();
    v.iter().map(|&(c, what)| format!("{}\t{}\t{what}\n", show(c), env().modules[decl(c).module as usize].name)).collect()
}
fn casts() -> &'static Map<Name, (usize, usize, usize, usize)> {
    static C: OnceLock<Map<Name, (usize, usize, usize, usize)>> = OnceLock::new();
    C.get_or_init(|| CASTS.iter().filter_map(|&(s, a, b, x, n)| Some((find(s)?, (a, b, x, n)))).collect())
}
#[derive(Default)]
struct St { has: Map<E, bool>, done: Map<E, E>, ctx: Vec<E>, cases: bool, fired: bool, /// prune.rs: in a proof, with the names of the variables
    proofs: bool, names: Map<E, Name> }
/// An index of the family at a case analysis: a variable, or a constructor (of this type, at these levels and parameters) on variables.
#[derive(Clone)]
enum Ix { Var(E), Con(Name, Name, Ls, Vec<E>, Vec<Ix>) }
/// Terms that give way to variables, and where these begin.
struct Gen { from: Vec<E>, to: Vec<E>, base: u32, done: Map<E, E> }
struct Cases { ixs: Vec<Ix>, own: Vec<E>, fam: E, goal: E, used: Vec<E>, level: L, old: E, motive: E }
fn ctors(j: Name) -> &'static [Name] { if let Kind::Ind(i) = &decl(j).kind { &i.ctors } else { unreachable!() } }
/// names_any on the type or the value of c, asked once for each of two tests.
fn names(c: Name, raw: Raw, which: u8, test: impl Fn(Name) -> bool) -> bool {
    use std::sync::atomic::{AtomicU8, Ordering::Relaxed};
    static KNOWN: std::sync::LazyLock<Vec<AtomicU8>> = std::sync::LazyLock::new(|| env().names.iter().map(|_| AtomicU8::new(0)).collect());
    if raw != decl(c).ty && !matches!(decl(c).kind, Kind::Def(v, _) | Kind::Thm(v) | Kind::Opaque(v) if v == raw) { return env().names_any(raw, test) }
    let (at, x) = (4 * which + 2 * (raw == decl(c).ty) as u8, &KNOWN[c as usize]);
    if x.load(Relaxed) >> at & 1 == 0 { x.fetch_or((1 | (env().names_any(raw, test) as u8) << 1) << at, Relaxed); }
    x.load(Relaxed) >> at & 2 != 0
}
fn confusion(c: Name) -> bool { decl(c).no_confusion || show(c).ends_with(".noConfusion") }

impl Cx {
    /// v is the value of the definition c, or with no ty the type of a theorem, which changes only if it repeats a changed body.
    pub(crate) fn decast(&mut self, c: Name, ls: Ls, ty: Option<E>, raw: Raw, v: E) -> E {
        if !names(c, raw, 0, |k| casts().contains_key(&k)) || casts().contains_key(&c) || confusion(c) || show(c).ends_with(KEEP) { return v }
        let k = &mut self.k;
        let old = (k.trail.len(), std::mem::take(&mut k.eager), std::mem::take(&mut k.mode), k.proofs, std::mem::take(&mut k.minimize));
        let mut r = v;
        for cases in [true, false] {
            let mut st = St { cases, ..St::default() };
            let w = self.dc(v, &mut st);
            if w == v || ty.is_none() && !st.fired { break }
            // the proofs inside may speak of the old body
            if let (None, Kind::Thm(p)) = (ty, &decl(c).kind) {
                let l = self.ls(ls);
                let p = self.import(*p, &decl(c).levels, &l);
                if attempt(|| self.check_against(p, v)).is_err() { r = w; CHANGED.lock().unwrap().push((c, "statement")) }
                break;
            }
            self.drop_to(old.0);
            let ok = attempt(|| { self.check_against(w, ty.unwrap()); let t = self.take(old.0); self.hard_kinds(t) & if boxes() { 7 } else { 15 } == 0 });   // the seal casts where a box opens
            self.k.mode = 0; self.k.eager = false;
            match ok { Ok(true) => { r = w; CHANGED.lock().unwrap().push((c, if st.fired { "body: case analysis" } else { "body: idle cast" })); break } Err(f) if f.kind == "steps" => std::panic::resume_unwind(Box::new(f)), _ => {} }
        }
        let k = &mut self.k;
        k.trail.truncate(old.0);
        (k.eager, k.mode, k.proofs, k.minimize) = (old.1, old.2, old.3, old.4);
        r
    }
    /// Lean's body of Quot.rec, where a term has it written out, as Quot.rec, which base makes primitive.
    pub(crate) fn refold(&mut self, c: Name, raw: Raw, e: E, what: &'static str) -> E {
        let e = self.by_fields(c, raw, e);
        static MARK: OnceLock<Option<(Name, Name)>> = OnceLock::new();
        let Some((mark, indep)) = *MARK.get_or_init(|| find("Quot.indepCoherent").zip(find("Quot.indep"))) else { return e };
        if !names(c, raw, 1, |k| k == indep) || show(c).starts_with("Quot.") { return e }
        fn go(c: &mut Cx, e: E, mark: Name, seen: &mut Map<E, E>) -> E {
            if let Some(&r) = seen.get(&e) { return r }
            let n = c.n(e).map(|x, _| go(c, x, mark, seen));
            let mut r = c.remk(e, n);
            let (_, xs) = c.spine(r);
            if xs.len() == 6 && c.is(r, "Eq.rec") && c.is(xs[1], "PSigma.fst") && c.is(xs[3], "PSigma.snd") {
                let (l, l2) = (*c.spine(xs[1]).1.last().unwrap(), *c.spine(xs[3]).1.last().unwrap());
                let mut ys = c.spine(l).1;
                if let Some(p) = ys.get_mut(4).filter(|p| c.head_const(**p).is_some_and(|k| k != mark && matches!(decl(k).kind, Kind::Thm(_)))) {
                    let (h, zs) = c.spine(*p);
                    let Const(k, ls) = c.n(h) else { unreachable!() };
                    let v = c.const_value(k, ls).unwrap();
                    *p = c.beta(v, &zs)
                }
                if l == l2 && ys.len() == 6 && c.is(l, "Quot.lift") && ys[5] == xs[4] && c.head_const(ys[4]) == Some(mark) {
                    let (h, mut zs) = c.spine(ys[4]);
                    let (Const(_, ls), rec) = (c.n(h), named("Quot.rec")) else { unreachable!() };
                    let ls: Vec<L> = decl(rec).levels.iter().map(|u| c.lss[ls as usize][decl(mark).levels.iter().position(|v| v == u).unwrap()]).collect();
                    zs.push(xs[4]);
                    if zs.len() == 6 { r = c.call("Quot.rec", &ls, &zs) }
                }
            }
            seen.insert(e, r);
            r
        }
        let r = go(self, e, mark, &mut Map::default());
        if r != e { CHANGED.lock().unwrap().push((c, what)) }
        r
    }
    /// A case analysis on a structure whose twin has no η, at a motive that does not name it, goes by the fields.
    fn by_fields(&mut self, c: Name, raw: Raw, e: E) -> E {
        /// the structure, the places of the major and the minor premise; a matcher has none
        static CASES: OnceLock<Map<Name, Option<(Name, usize, usize)>>> = OnceLock::new();
        if !crate::base::twins() { return e }
        let cases = CASES.get_or_init(|| {
            let (all, mut m) = (crate::items::all_constants(), Map::default());
            for &s in all.iter().filter(|&&s| crate::base::made(s).is_some() && !crate::base::view(s)) {
                let Kind::Ind(i) = &decl(s).kind else { unreachable!() };
                for (x, a, b) in [("rec", 2, 1), ("casesOn", 1, 2), ("recOn", 1, 2)] { if let Some(k) = find(&format!("{}.{x}", show(s))) { m.insert(k, Some((s, i.params + a, i.params + b))); } }
            }
            let more: Vec<Name> = all.iter().copied().filter(|&k| decl(k).matcher && matches!(decl(k).kind, Kind::Def(v, _) if env().names_any(v, |x| m.contains_key(&x)))).collect();
            m.extend(more.into_iter().map(|k| (k, None)));
            m
        });
        if cases.contains_key(&c) || !env().names_any(raw, |k| cases.contains_key(&k)) { return e }
        fn go(c: &mut Cx, e: E, cases: &Map<Name, Option<(Name, usize, usize)>>, left: &mut u32, seen: &mut Map<E, E>) -> E {
            if let Some(&r) = seen.get(&e) { return r }
            let (h, xs) = c.spine(e);
            let r = if xs.is_empty() { let n = c.n(e).map(|x, _| go(c, x, cases, left, seen)); c.remk(e, n) } else {
                let h = go(c, h, cases, left, seen);
                let xs: Vec<E> = xs.iter().map(|&x| go(c, x, cases, left, seen)).collect();
                let plain = c.apps(h, &xs);
                match c.n(h) {
                    Const(k, ls) => match cases.get(&k) {
                        Some(&Some((s, major, minor))) if c.made(s, h) => {
                            let (n, z) = (major.max(minor) + 1, c.lzero());
                            let one = c.lsucc(z);
                            let [a, b] = [z, one].map(|l| { let x = c.mk(Sort(l)); xs.get(n - 3).map(|&m| { let m = c.beta(m, &[x]); c.head_beta(m) }) });
                            if xs.len() < n || a != b { *left += 1; plain } else {
                                let Kind::Ctor { params, fields, .. } = decl(ctors(s)[0]).kind else { unreachable!() };
                                let (f, ys) = c.spine(xs[major]);
                                let fs: Vec<E> = if c.head_const(f) == Some(ctors(s)[0]) && ys.len() == params + fields { ys[params..].to_vec() } else { (0..fields).map(|i| c.mk(Proj(s, i as u32, xs[major]))).collect() };
                                c.beta(xs[minor], &[&fs[..], &xs[n..]].concat())
                            }
                        }
                        Some(None) if xs.len() >= env().binders(decl(k).ty).len() => {
                            let v = c.const_value(k, ls).unwrap();
                            let (v, mut more) = (c.beta(v, &xs), 0);
                            let r = go(c, v, cases, &mut more, &mut Map::default());
                            if more == 0 && r != v { r } else { *left += more; plain }
                        }
                        _ => plain,
                    },
                    _ => plain,
                }
            };
            seen.insert(e, r);
            r
        }
        go(self, e, cases, &mut 0, &mut Map::default())
    }
    fn has_cast(&self, e: E, st: &mut St) -> bool {
        match self.n(e) {
            Const(c, _) => casts().contains_key(&c) || confusion(c),
            App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..) => {
                if let Some(&r) = st.has.get(&e) { return r }
                let mut r = false;
                self.n(e).map(|x, _| { r = r || self.has_cast(x, st); x });
                st.has.insert(e, r);
                r
            }
            _ => false,
        }
    }
    fn next_level(&self, st: &St) -> u32 { st.ctx.last().map_or(0, |&x| self.level(x)) + 1 }
    fn dc(&mut self, e: E, st: &mut St) -> E {
        if !self.has_cast(e, st) { return e }
        if let Some(&r) = st.done.get(&e) { return r }
        let r = if self.is_proof(e) != st.proofs { e } else {
            match self.n(e) {
                Lam(a, b) | Pi(a, b) | Let(a, _, b) => {
                    let (a, level) = (self.dc(a, st), self.next_level(st));
                    let v = if let Let(_, v, _) = self.n(e) { self.dc(v, st) } else { 0 };
                    let x = if let Let(..) = self.n(e) { self.let_local(level, a, v, 0) } else { self.local(level, a, 0) };
                    let b = self.kinst(b, &[x]);
                    if let (true, Some(n)) = (st.proofs, self.binder_name(e)) { st.names.insert(x, n); }
                    st.ctx.push(x);
                    let b = self.dc(b, st);
                    st.ctx.pop();
                    let b = self.abstr(b, &[x]);
                    self.remk(e, match self.n(e) { Lam(..) => Lam(a, b), Pi(..) => Pi(a, b), _ => Let(a, v, b) })
                }
                Proj(s, i, x) => { let x = self.dc(x, st); self.mk(Proj(s, i, x)) }
                App(..) => {
                    let (h, xs) = self.spine(e);
                    if let Some(r) = self.idle(h, &xs, st.proofs).or_else(|| self.direct_cases(h, &xs, st)) { self.dc(r, st) } else {
                        let h = self.dc(h, st);
                        let xs: Vec<E> = xs.iter().map(|&x| self.dc(x, st)).collect();
                        self.apps(h, &xs)
                    }
                }
                _ => e,
            }
        };
        st.done.insert(e, r);
        r
    }
    /// A proof with its case analyses at variable indices made direct. ctx: the variables in scope, by level, with their names.
    pub(crate) fn direct_proof(&mut self, e: E, ctx: &[E], names: Map<E, Name>) -> E {
        let mut st = St { cases: true, proofs: true, ctx: ctx.to_vec(), names, ..St::default() };
        let r = self.quiet(|c| c.dc(e, &mut st));
        if st.fired { r } else { e }
    }
    fn name_binders(&mut self, mut e: E, xs: &[E], names: &Map<E, Name>) {
        for x in xs { let (Lam(_, b) | Pi(_, b)) = self.n(e) else { return }; if let Some(&n) = names.get(x) { self.named.entry(e).or_insert(n); } e = b }
    }
    fn idle(&mut self, h: E, xs: &[E], written: bool) -> Option<E> {
        let Const(c, _) = self.n(h) else { return None };
        if confusion(c) {
            let mut e = self.apps(h, xs);
            loop {
                e = self.whc(e, false);
                let h = self.head(e);
                let Const(d, _) = self.n(h) else { return Some(e) };
                if ci(d).kind == CK::Rec { return None }
                if !(ci(d).kind == CK::Def && (confusion(d) || decl(d).aux_rec || casts().contains_key(&d) || !written && show(d) == "id")) { return Some(e) }
                e = self.unfold(e, h)
            }
        }
        let &(a, b, x, n) = casts().get(&c)?;
        if written { return (xs.len() >= n && xs[a] == xs[b]).then(|| self.kbeta(xs[x], &xs[n..])) }
        (xs.len() >= n && self.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(xs[a], xs[b]))) == Some(true)).then(|| self.kbeta(xs[x], &xs[n..]))
    }
    fn mentions(&mut self, e: E, xs: &[E]) -> bool { if self.k.minimize { self.k.steps += 200; self.tick() } let mut s = xs.to_vec(); s.sort_by_key(|&x| self.level(x)); self.abstr(e, &s) != e }
    /// e with ys for the locals xs, in any order.
    fn replace(&mut self, e: E, xs: &[E], ys: &[E]) -> E {
        let mut p: Vec<(E, E)> = xs.iter().copied().zip(ys.iter().copied()).collect();
        p.sort_by_key(|p| self.level(p.0));
        let (xs, ys): (Vec<E>, Vec<E>) = p.into_iter().unzip();
        self.subst(e, &xs, &ys)
    }
    /// Copies of the locals ds from this level on, with ys for xs in their types; both lists grow.
    fn copies(&mut self, ds: &[E], xs: &mut Vec<E>, ys: &mut Vec<E>, level: u32) -> Vec<E> {
        ds.iter().enumerate().map(|(k, &d)| {
            let t = self.local_type(d);
            let t = self.replace(t, xs, ys);
            let y = self.local(level + k as u32, t, 0);
            xs.push(d); ys.push(y);
            y
        }).collect()
    }
    /// I.casesOn (fun is' x' => is = is' → x ≍ x' → G) is x minors rfl … as I.casesOn (fun is x => G) is x minors'.
    fn direct_cases(&mut self, h: E, xs: &[E], st: &mut St) -> Option<E> {
        let Const(c, ls) = self.n(h) else { return None };
