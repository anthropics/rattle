// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Translates inductive types with their constructors and recursors, as decl.rs does for other constants. A type becomes a record or a
//! data type, and gets a code: a map into V⁰, the iterative sets, with a proof inj that it is injective, built from the lemmas of
//! Base/Inductive.antt. A predicate becomes a record of proofs, or the least predicate that is closed under its constructors.
use crate::env::*;
use crate::fail;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

/// Record and PropRecord are for types with η (Ind::structure_like); a PropRecord is a proposition whose fields are all proofs.
#[derive(Clone, Copy, PartialEq)]
enum Class { Record, PropRecord, Data, Pred }
/// A type of the block. The local x stands for it at the parameters, and idx are locals for its indices.
struct Family { c: Name, x: E, idx: Vec<E>, sort: L }
/// A recursive field, of the type ∀ ys, (family fam) idx.
struct RecField { fam: usize, ys: Vec<E>, idx: Vec<E> }
/// A constructor of the family fam. ty is its type at the parameters, with the families' locals for the types; idx are its result's indices.
struct Ctor { c: Name, fam: usize, ty: E, fields: Vec<E>, recs: Vec<Option<RecField>>, idx: Vec<E> }
/// Types that are declared together, at the levels ls and the parameters ps. top is a level above all of the block's locals.
struct Block { ls: Ls, ps: Vec<E>, fams: Vec<Family>, cons: Vec<Ctor>, class: Class, top: u32 }

pub fn label(item: ItemId, i: usize) -> String { crate::names::field(level::item_const(item).0, i) }

/// The part of a recursive structure's item that is the projection of field i.
fn part_of_field(i: usize) -> &'static str {
    static PARTS: std::sync::LazyLock<Vec<String>> = std::sync::LazyLock::new(|| (0..64).map(|i| format!("proj{i}")).collect());
    &PARTS[i]
}
/// Field i of v : w, where w is a structure. Some only if w is recursive, because it is then a data type and not a record.
pub fn project(tr: &mut Tr, v: A, w: E, i: usize) -> Option<A> {
    let (f, xs) = tr.cx.spine(w);
    let Const(c, ls) = tr.cx.n(f) else { return None };
    if ind(c).structure_like() { return None }
    let (u, s) = tr.use_sig(c, ls);
    let (g, t) = (tr.global(&u, part_of_field(i)), tr.cx.const_type(c, ls));
    let g = tr.telescope(g, t, &s, &s.takes, &xs, false).0;
    Some(tr.l.o.app(g, v))
}

/// a with m's terms for variables. It doesn't rename binders, so no binder of a may capture a variable of these terms.
fn subst(o: &mut Out, a: A, m: &Map<V, A>) -> A {
    fn under(o: &mut Out, v: V, b: A, m: &Map<V, A>, seen: &mut Map<A, A>) -> A {
        if !m.contains_key(&v) { return go(o, b, m, seen) }
        let mut m = m.clone();
        m.remove(&v);
        go(o, b, &m, &mut Map::default())
    }
    fn list(o: &mut Out, l: List, m: &Map<V, A>, seen: &mut Map<A, A>) -> List {
        let xs: Vec<A> = o.lists[l as usize].clone().into_iter().map(|x| go(o, x, m, seen)).collect();
        o.list(&xs)
    }
    fn go(o: &mut Out, a: A, m: &Map<V, A>, seen: &mut Map<A, A>) -> A {
        if let Some(&r) = seen.get(&a) { return r }
        let n = match o.n(a) {
            AN::Var(v) => return m.get(&v).copied().unwrap_or(a),
            AN::App(f, x) => { let f = go(o, f, m, seen); AN::App(f, go(o, x, m, seen)) }
            AN::Named(f, k, s, x) => { let f = go(o, f, m, seen); AN::Named(f, k, s, go(o, x, m, seen)) }
            AN::Lam(v, b) => AN::Lam(v, under(o, v, b, m, seen)),
            AN::Pi(v, t, b) => { let t = go(o, t, m, seen); AN::Pi(v, t, under(o, v, b, m, seen)) }
            AN::Sigma(v, t, b) => { let t = go(o, t, m, seen); AN::Sigma(v, t, under(o, v, b, m, seen)) }
            AN::Let(v, t, e, b) => { let t = go(o, t, m, seen); let e = go(o, e, m, seen); AN::Let(v, t, e, under(o, v, b, m, seen)) }
            AN::Ann(t, e) => { let t = go(o, t, m, seen); AN::Ann(t, go(o, e, m, seen)) }
            AN::Proj(x, l) => AN::Proj(go(o, x, m, seen), l),
            AN::Record(l, xs) => AN::Record(l, list(o, xs, m, seen)),
            AN::Tuple(xs) => AN::Tuple(list(o, xs, m, seen)),
            AN::Coe(v, l) => {
                let mut xs = o.lists[l as usize].clone();
                for k in 0..4 { xs[k] = if k == 2 { under(o, v, xs[k], m, seen) } else { go(o, xs[k], m, seen) } }
                AN::Coe(v, o.list(&xs))
            }
            AN::Unfold(k, e) => AN::Unfold(k, go(o, e, m, seen)),
            AN::Elim(x, ms, cs) => { let x = go(o, x, m, seen); let ms = list(o, ms, m, seen); AN::Elim(x, ms, list(o, cs, m, seen)) }
            AN::Case(c, s, b) => AN::Case(c, s, go(o, b, m, seen)),
            AN::TLam(v, t, b) => { let t = go(o, t, m, seen); AN::TLam(v, t, under(o, v, b, m, seen)) }
            n => n,
        };
        let r = o.mk(n);
        seen.insert(a, r);
        r
    }
    if m.is_empty() { a } else { go(o, a, m, &mut Map::default()) }
}

/// Whether one of the locals xs occurs in e. xs[0] must have the lowest level.
fn mentions(cx: &Cx, e: E, xs: &[E]) -> bool {
    let (low, mut todo, mut seen) = (cx.level(xs[0]), vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if cx.level(e) < low || !seen.insert(e) { continue }
        if xs.contains(&e) { return true }
        cx.n(e).map(|x, _| { todo.push(x); x });
    }
    false
}
/// e with the locals xs for the types of the block at their np parameters.
fn replace(cx: &mut Cx, e: E, all: &[Name], np: usize, xs: &[E], seen: &mut Map<E, E>) -> E {
    if let Some(&r) = seen.get(&e) { return r }
    let r = match cx.n(e) {
        App(..) | Const(..) => {
            let (f, ys) = cx.spine(e);
            let k = if let Const(c, _) = cx.n(f) { all.iter().position(|&t| t == c) } else { None };
            let (g, from) = match k {
                Some(k) => { if ys.len() < np { fail!("ind", "{} is used without all its parameters", show(all[k])) } (xs[k], np) }
                None => (if let Const(..) = cx.n(f) { f } else { replace(cx, f, all, np, xs, seen) }, 0),
            };
            let ys: Vec<E> = ys[from..].iter().map(|&y| replace(cx, y, all, np, xs, seen)).collect();
            cx.apps(g, &ys)
        }
        n => { let m = n.map(|x, _| replace(cx, x, all, np, xs, seen)); cx.remk(e, m) }
    };
    seen.insert(e, r);
    r
}
/// The type of c applied to the parameters ps.
fn at_params(tr: &mut Tr, c: Name, ls: Ls, ps: &[E]) -> E {
    let mut t = tr.cx.const_type(c, ls);
    for _ in ps { let Pi(_, b) = tr.cx.n(t) else { fail!("ind", "the type of {} doesn't start with a Π for each parameter", show(c)) }; t = b }
    tr.cx.inst(t, ps)
}
/// A local at this level or above, named as the binder b.
fn local_at(tr: &mut Tr, b: E, level: u32, ty: E, tag: u32) -> E {
    let z = tr.cx.lzero();
    let s = tr.cx.mk(Sort(z));
    let floor = tr.cx.local(level - 1, s, DATA);
    tr.fresh(b, ty, tag, &[floor])
}
/// The block of t at the levels ls and the parameters ps, with locals from the level base on.
/// A type with η is a record, and a record is declared alone.
fn records_alone(t: Name) {
    let all = &ind(t).all;
    if all.len() > 1 && all.iter().any(|&c| ind(c).structure_like()) { fail!("mutual", "{} is declared together with other types, and one of them is a structure that isn't recursive", show(t)) }
}
fn open_block(tr: &mut Tr, t: Name, ls: Ls, ps: &[E], base: u32) -> Block {
    let all = &ind(t).all;
    records_alone(t);
    let m = all.len() as u32;
    let (mut fams, mut top) = (vec![], base + m);
    for (j, &c) in all.iter().enumerate() {
        let (mut r, mut idx) = (at_params(tr, c, ls, ps), vec![]);
        let sort = loop {
            match tr.cx.n(r) {
                Pi(a, b) => { let g = tr.first_tag(a); let y = local_at(tr, r, top, a, g); top = tr.cx.level(y) + 1; idx.push(y); r = tr.cx.inst(b, &[y]) }
                Sort(l) => break l,
                _ => { let w = tr.cx.whnf(r); if w == r { fail!("ind", "the type of {} doesn't end in a Sort", show(c)) } r = w }
            }
        };
        let ty = tr.cx.bind(Pi, &idx, r);
        let x = tr.cx.local(base + j as u32, ty, if tr.cx.is_zero(sort) { DATA } else { UNBUNDLED });
        fams.push(Family { c, x, idx, sort });
    }
    let prop = tr.cx.is_zero(fams[0].sort);
    let xs: Vec<E> = fams.iter().map(|f| f.x).collect();
    let structure = ind(t).structure_like();
    let (mut cons, mut proofs) = (vec![], true);
    for (j, &c) in all.iter().enumerate() {
        for &k in &ind(c).ctors {
            let ty = at_params(tr, k, ls, ps);
            let ty = replace(&mut tr.cx, ty, all, ps.len(), &xs, &mut Map::default());
            let (mut r, mut fields, mut recs) = (ty, vec![], vec![]);
            let record = structure && (!prop || tr.cx.open_pis(ty, top, usize::MAX).0.iter().all(|&x| { let a = tr.cx.local_type(x); tr.cx.is_prop(a) }));
            while let Pi(a, b) = tr.cx.n(r) {
                let (mut a, mut rec) = (a, None);
                if mentions(&tr.cx, a, &xs) {
                    let (mut u, mut ys, mut l) = (a, vec![], top + 1);
                    loop {
                        if let Pi(d, e) = tr.cx.n(u) {
                            let g = tr.first_tag(d);
                            let y = local_at(tr, u, l, d, g);
                            l = tr.cx.level(y) + 1;
                            ys.push(y);
                            u = tr.cx.inst(e, &[y]);
                            continue;
                        }
                        let (h, idx) = tr.cx.spine(u);
                        if let Some(fam) = xs.iter().position(|&x| x == h) { rec = Some(RecField { fam, ys: ys.clone(), idx }); break }
                        let w = tr.cx.whnf(u);
                        if w == u { fail!("nested", "{} has a field of a nested type, which isn't supported", show(k)) }
                        u = w;
                    }
                    if !prop { a = tr.cx.bind(Pi, &ys, u) }
                }
                let proof = tr.cx.is_prop(a);
                proofs &= proof;
                let g = if !proof { DATA } else if prop && !structure { proof_tag(EL) } else { proof_tag(tr.field_shape(a, (!prop).then_some(fams[0].sort), record)) };
                let x = local_at(tr, r, top, a, g);
                top = tr.cx.level(x) + 1;
                if let Some(f) = &rec { top = top.max(tr.cx.above(&f.ys)) }
                fields.push(x);
                recs.push(rec);
                r = tr.cx.inst(b, &[x]);
            }
            cons.push(Ctor { c: k, fam: j, ty, fields, recs, idx: tr.cx.spine(r).1 });
        }
    }
    let class = match (prop, structure) { (false, true) => Class::Record, (false, false) => Class::Data, (true, true) if proofs => Class::PropRecord, _ => Class::Pred };
    Block { ls, ps: ps.to_vec(), fams, cons, class, top }
}
fn item_at(tr: &mut Tr, c: Name, ls: Ls) -> ItemId { level::resolve(&mut tr.cx, c, ls).item }
fn new_var(tr: &mut Tr, hint: &str) -> (V, A) { let v = tr.l.o.new_var(hint, 0); (v, tr.l.o.var(v)) }
fn slot(item: ItemId, name: String, kind: &'static str, binders: Vec<Binder>, result: A, body: Body) -> Slot {
    Slot { name, lean: show(level::item_const(item).0).into(), kind, levels: level::level_params(item), binders, result, body, abbrev: false, unfolding: vec![], mutual: 0 }
}
fn pis(tr: &mut Tr, xs: &[E], mut r: A) -> A {
    for &x in xs.iter().rev() { let (t, v) = (tr.local_ty(x, false), tr.v(x, false)); r = tr.l.o.mk(AN::Pi(v, t, r)) }
    r
}
fn vars(tr: &mut Tr, xs: &[E]) -> Vec<V> { xs.iter().map(|&x| tr.v(x, false)).collect() }
fn record(o: &mut Out, labels: &[String], xs: &[A]) -> A {
    let ls: Vec<Sym> = labels.iter().map(|l| o.sym(l)).collect();
    let (ls, xs) = (o.list(&ls), o.list(xs));
    o.mk(AN::Record(ls, xs))
}
/// Gives these binders the form of indices: a type comes bundled with its code, and a proof is under El.
fn plain_indices(s: &mut Sig, from: usize, to: usize, explicit: bool) {
    for i in from..to.min(s.params.len()) {
        let p = &mut s.params[i];
        if explicit { p.mode = Mode::Explicit }
        p.kind = if let PK::Proof(_) = p.kind { PK::Proof(EL) } else { PK::Data };
        s.takes[i] = false;
        s.coded_takes[i] = false;
    }
}
/// The shape that keeps the written Π of the proposition t, and has El for the bound proofs and the result.
fn flat_shape(tr: &mut Tr, t: E) -> Sh {
    let Pi(a, b) = tr.cx.n(t) else { return EL };
    let d = tr.cx.is_prop(a).then_some(EL);
    let x = tr.fresh(t, a, DATA, &[t]);
    let b = tr.cx.inst(b, &[x]);
    let c = flat_shape(tr, b);
    tr.sh(Shape::Pi(d, c))
}

// Codes

/// A variable with its type, and the type's code, AnTT level and Lean sort (1 for a proposition).
#[derive(Clone)]
struct CodedVar { v: V, ty: A, code: A, lev: String, sort: L }
/// A field of a constructor, translated.
enum Field { Data(CodedVar), Proof(V, A, String, L), Rec { v: V, fam: usize, ys: Vec<CodedVar>, idx: Vec<A> } }
impl Field { fn v(&self) -> V { match self { Field::Data(t) => t.v, Field::Proof(v, ..) | Field::Rec { v, .. } => *v } } }
fn coded_var(tr: &mut Tr, x: E) -> CodedVar { let t = tr.cx.local_type(x); CodedVar { v: tr.v(x, false), ty: tr.ty(t), code: tr.code(t), lev: tr.alev(t), sort: data_sort(tr, t) } }
/// The sort of t, and 1 for a proposition.
fn data_sort(tr: &mut Tr, t: E) -> L { let l = tr.cx.sort_of(t); if tr.cx.is_zero(l) { tr.cx.lsucc(l) } else { l } }
/// The translations of idx as indices of the family x.
fn index_terms(tr: &mut Tr, x: E, idx: &[E]) -> Vec<A> {
    let e = tr.cx.apps(x, idx);
    let (mut a, mut r) = (tr.ty(e), vec![]);
    while let AN::App(f, y) = tr.l.o.n(a) { r.push(y); a = f }
    r.reverse();
    r
}
fn fields_of(tr: &mut Tr, b: &Block, k: &Ctor) -> Vec<Field> {
    k.fields.iter().zip(&k.recs).map(|(&x, r)| match r {
        Some(r) => Field::Rec { v: tr.v(x, false), fam: r.fam, ys: r.ys.iter().map(|&y| coded_var(tr, y)).collect(), idx: index_terms(tr, b.fams[r.fam].x, &r.idx) },
        None if tr.cx.tag(x) > 1 => {
            let (z, a) = (tr.cx.lzero(), tr.cx.local_type(x));
            let l = tr.form_sort(tr.cx.tag(x) - 2, a).unwrap_or_else(|| tr.cx.lsucc(z));
            Field::Proof(tr.v(x, false), tr.local_ty(x, false), level::alevel(&tr.cx, l), l)
        }
        None => Field::Data(coded_var(tr, x)),
    }).collect()
}
/// The types of n variables as one nested Σ-type, with its code and level. ty and code are NONE if n is 0.
struct Bundle { ty: A, code: A, lev: String, n: usize }
fn bundle(tr: &mut Tr, idx: &[E]) -> Bundle {
    let ts: Vec<CodedVar> = idx.iter().map(|&y| coded_var(tr, y)).collect();
    sigma(tr, &ts)
}
fn sigma(tr: &mut Tr, ts: &[CodedVar]) -> Bundle {
    let Some(last) = ts.last() else { return Bundle { ty: NONE, code: NONE, lev: String::new(), n: 0 } };
    let (mut ty, mut code, mut l) = (last.ty, last.code, last.sort);
    for k in (0..ts.len() - 1).rev() {
        let (t, ls) = (&ts[k], format!("{}, {}", ts[k].lev, level::alevel(&tr.cx, l)));
        let (f, g) = (tr.l.o.lam(t.v, ty), tr.l.o.lam(t.v, code));
        code = tr.l.o.call("Σ_coded'", &ls, &[t.ty, f, t.code, g]);
        ty = tr.l.o.mk(AN::Sigma(t.v, t.ty, ty));
        l = tr.cx.lmk(LN::Max(t.sort, l));
    }
    Bundle { ty, code, lev: level::alevel(&tr.cx, l), n: ts.len() }
}
/// xs, which must not be empty, as a point of a nested Σ-type. parts splits it again.
fn nest(o: &mut Out, xs: &[A]) -> A { let (&l, r) = xs.split_last().unwrap(); r.iter().rev().fold(l, |t, &x| o.tuple(&[x, t])) }
fn parts(o: &mut Out, mut w: A, n: usize) -> Vec<A> {
    let mut r = vec![];
    for k in 0..n { if k + 1 == n { r.push(w) } else { r.push(o.proj(w, "0")); w = o.proj(w, "1") } }
    r
}
/// What the codes of a block are built over: its AnTT level tau and the next one, each type at the parameters, the indices of each,
/// and a variable i of the interval, for paths.
/// There are two ways to prove inj. By paths, it works for all types but doesn't compute. By Id and J, it computes (see inj_computes).
struct Codes { tau: String, above: String, heads: Vec<A>, bundles: Vec<Bundle>, i: (V, A) }
impl Codes {
    fn pairs(&self, o: &mut Out, xs: &[A]) -> A {
        let Some((&l, r)) = xs.split_last() else { return o.global("ind_nil", &self.tau) };
        r.iter().rev().fold(l, |t, &x| o.call("ind_pair", &self.tau, &[x, t]))
    }
    /// The code of the fields, with the values that m gives them. hyps has the codes of the recursive fields. Proofs don't count.
    fn fields_code(&self, o: &mut Out, fs: &[Field], m: &Map<V, A>, hyps: &Map<V, A>) -> A {
        let mut xs = vec![];
        for f in fs {
            match f {
                Field::Proof(..) => {}
                Field::Data(t) => {
                    let x = o.var(t.v);
                    let r = o.call("ind_field", &format!("{}, {}", t.lev, self.tau), &[t.ty, t.code, x]);
                    xs.push(subst(o, r, m))
                }
                Field::Rec { v, ys, .. } => {
                    let vs: Vec<A> = ys.iter().map(|y| o.var(y.v)).collect();
                    let mut r = o.apps(hyps[v], &vs);
                    for y in ys.iter().rev() { let g = o.lam(y.v, r); r = o.call("ind_branches", &format!("{}, {}", y.lev, self.tau), &[y.ty, y.code, g]) }
                    xs.push(subst(o, r, m))
                }
            }
        }
        self.pairs(o, &xs)
    }
    /// a at m, as a function of i.
    fn line(&self, o: &mut Out, a: A, m: &Map<V, A>) -> A { let a = subst(o, a, m); o.lam(self.i.0, a) }
    /// A new variable w of the Σ-type of the indices of the type j, and that type at the parts of w.
    fn family(&self, o: &mut Out, j: usize) -> (V, A) {
        let w = o.new_var("w", 0);
        let x = o.var(w);
        let ps = parts(o, x, self.bundles[j].n);
        (w, o.apps(self.heads[j], &ps))
    }
    fn total(&self, o: &mut Out, j: usize) -> A { let (w, f) = self.family(o, j); o.mk(AN::Sigma(w, self.bundles[j].ty, f)) }
    /// Turns e, an equation in total(j), into one between x and y at the given indices. by is the lemma, ind_refit or same_refit.
    fn refit(&self, o: &mut Out, j: usize, by: &str, indices: A, x: A, y: A, e: A) -> A {
        let (b, (w, f)) = (&self.bundles[j], self.family(o, j));
        let f = o.lam(w, f);
        o.call(by, &format!("{}, {}", b.lev, self.tau), &[b.ty, b.code, f, indices, x, y, e])
    }
    /// The path between x and y, two values of the recursive field f that are applied to k arguments. q equates their codes.
    fn below(&self, o: &mut Out, f: &Field, k: usize, (x, y, hyp, q): (A, A, A, A), mi: &Map<V, A>, m1: &Map<V, A>) -> A {
        let Field::Rec { fam, ys, idx, .. } = f else { unreachable!() };
        if k == ys.len() {
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            args.extend([y, q]);
            let r = o.apps(hyp, &args);
            if idx.is_empty() { return r }
            let l = nest(o, idx);
            let l = self.line(o, l, mi);
            return self.refit(o, *fam, "ind_refit", l, x, y, r);
        }
        let t = &ys[k];
        let mut rest = o.apps(self.heads[*fam], idx);
        for z in ys[k + 1..].iter().rev() { rest = o.mk(AN::Pi(z.v, z.ty, rest)) }
        let rest = o.lam(t.v, rest);
        let (c, d, cc) = (self.line(o, t.ty, mi), self.line(o, rest, mi), self.line(o, t.code, mi));
        let (lv, qv, ls) = (o.new_var("l", 0), o.new_var("q", 0), format!("{}, {}", t.lev, self.tau));
        let (l, q2, d0, d1) = (o.var(lv), o.var(qv), o.mk(AN::Dim(0)), o.mk(AN::Dim(1)));
        let (l0, l1, li) = (o.app(l, d0), o.app(l, d1), o.app(l, self.i.1));
        let (mut mi, mut m1) = (mi.clone(), m1.clone());
        mi.insert(t.v, li);
        m1.insert(t.v, l1);
        let next = (o.app(x, l0), o.app(y, l1), o.app(hyp, l0), q2);
        let r = self.below(o, f, k + 1, next, &mi, &m1);
        let (e, blank) = (o.call("ind_branches_path", &ls, &[c, cc, q, l]), o.global("_", ""));
        let r = o.mk(AN::Let(qv, blank, e, r));
        let r = o.lam(lv, r);
        o.call("ind_fun_path", &ls, &[c, d, x, y, r])
    }
    /// Makes a path for each field from p, an equation between the fields' codes at m0 and at m1.
    /// The result is the path that end builds from the fields' values at i.
    fn paths(&self, o: &mut Out, fs: &[Field], m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A, end: impl FnOnce(&mut Out, &Map<V, A>) -> A) -> A {
        let (mut mi, mut lets): (Map<V, A>, Vec<(V, A)>) = Default::default();
        let mut left = fs.iter().filter(|f| !matches!(f, Field::Proof(..))).count();
        for f in fs {
            let v = f.v();
            let (x, y) = (m0.get(&v).copied().unwrap_or_else(|| o.var(v)), m1[&v]);
            let e = if let Field::Proof(_, t, lev, _) = f {
                let l = subst(o, *t, &mi);
                if l == *t { mi.insert(v, x); continue }
                let l = o.lam(self.i.0, l);
                o.call("ind_law", lev, &[l, x])
            } else {
                left -= 1;
                let q = if left == 0 { p } else {
                    let (q, r, w) = (o.call("ind_fst", &self.tau, &[p]), o.call("ind_snd", &self.tau, &[p]), o.new_var("p", 0));
                    lets.push((w, r));
                    p = o.var(w);
                    q
                };
                if let Field::Data(t) = f {
                    let (a, c) = (self.line(o, t.ty, &mi), self.line(o, t.code, &mi));
                    o.call("ind_field_path", &format!("{}, {}", t.lev, self.tau), &[a, c, x, y, q])
                } else { self.below(o, f, 0, (x, y, hyps[&v], q), &mi, m1) }
            };
            let w = o.new_var("e", 0);
            lets.push((w, e));
            let e = o.var(w);
            mi.insert(v, o.app(e, self.i.1));
        }
        let r = end(o, &mi);
        let (r, blank) = (o.lam(self.i.0, r), o.global("_", ""));
        lets.iter().rev().fold(r, |r, &(w, e)| o.mk(AN::Let(w, blank, e, r)))
    }
    /// The statement that x, at the indices is, and y, at js, are equal if their codes are.
    fn goal(&self, o: &mut Out, j: usize, vcode: A, computes: bool, (is, x): (&[A], A), (js, y): (&[A], A)) -> A {
        let (u, a, b) = (o.global("V⁰", &self.tau), o.apps(vcode, is), o.apps(vcode, js));
        let (a, b) = (o.app(a, x), o.app(b, y));
        let mut from = o.path(&self.above, u, a, b);
        if computes { from = o.call("Prf", &self.above, &[from]) }
        let to = if is.is_empty() { o.call(if computes { "Id" } else { "Path" }, &self.tau, &[self.heads[j], x, y]) } else {
            let (t, i, k) = (self.total(o, j), nest(o, is), nest(o, js));
            let (x, y) = (o.tuple(&[i, x]), o.tuple(&[k, y]));
            o.call(if computes { "Id" } else { "Path" }, &self.tau, &[t, x, y])
        };
        let v = o.blank();
        o.mk(AN::Pi(v, from, to))
    }
}
/// Whether the code of c gets an inj that computes. It doesn't if a recursive field is a function, or if c is a record
/// with a field whose values aren't made of constructors alone, such as a function, a type or a quotient.
fn inj_computes(tr: &mut Tr, c: Name) -> bool {
    static KNOWN: std::sync::LazyLock<std::sync::Mutex<Map<Name, bool>>> = std::sync::LazyLock::new(Default::default);
    let d = ind(c);
    if d.reflexive { return false }
    if !d.structure_like() { return true }
    if let Some(&r) = KNOWN.lock().unwrap().get(&c) { return r }
    if !tr.cx.side { return tr.aside(|t| inj_computes(t, c)).unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f))) }
    let (_, ls) = tr.own(d.ctors[0]);
    let t = tr.cx.const_type(d.ctors[0], ls);
    let (xs, _) = tr.cx.open_pis(t, 1, usize::MAX);
    let r = xs[d.params..].iter().all(|&x| {
        let t = tr.cx.local_type(x);
        if tr.cx.is_prop(t) { return true }
        let w = tr.cx.quiet(|cx| cx.whnf(t));
        match tr.cx.n(tr.cx.head(w)) {
            Pi(..) | Sort(_) => false,
            Const(k, _) => match decl(k).kind { Kind::Ind(_) => inj_computes(tr, k), Kind::Quot | Kind::Axiom | Kind::Opaque(_) => false, _ => true },
            _ => true,
        }
    });
    KNOWN.lock().unwrap().insert(c, r);
    r
}
/// For an inj that computes: the fields of a constructor that are coded as one Σ-type. They are the data, and the proofs
/// that the type or code of a later such field mentions.
struct Kept { vs: Vec<V>, all: Bundle }
fn kept(tr: &mut Tr, fs: &[Field]) -> Kept {
    let (mut ts, mut named): (Vec<CodedVar>, Set<V>) = Default::default();
    for f in fs.iter().rev() {
        let t = match f {
            Field::Data(t) => t.clone(),
            &Field::Proof(v, ty, ref lev, sort) if named.contains(&v) => {
                let o = &mut tr.l.o;
                let (a, b) = (o.new_var("a", 0), o.new_var("_", 0));
                let x = o.var(a);
                let h = o.call("same_refl", lev, &[ty, x]);
                let h = o.lams(&[a, b], h);
                CodedVar { v, ty, code: o.call("same_law", lev, &[ty, h]), lev: lev.clone(), sort }
            }
            _ => continue,
        };
        named.extend(tr.l.o.variables(&[t.ty, t.code]));
        ts.push(t);
    }
    ts.reverse();
    Kept { vs: ts.iter().map(|t| t.v).collect(), all: sigma(tr, &ts) }
}
impl Codes {
    fn tuple(&self, o: &mut Out, k: &Kept, m: &Map<V, A>) -> A { let xs: Vec<A> = k.vs.iter().map(|&v| m[&v]).collect(); nest(o, &xs) }
    fn kept_code(&self, o: &mut Out, fs: &[Field], k: &Kept, m: &Map<V, A>, hyps: &Map<V, A>) -> A {
        let mut xs = vec![];
        if k.all.n > 0 { let t = self.tuple(o, k, m); xs.push(o.call("ind_field", &format!("{}, {}", k.all.lev, self.tau), &[k.all.ty, k.all.code, t])) }
        xs.extend(fs.iter().filter_map(|f| hyps.get(&f.v())));
        self.pairs(o, &xs)
    }
    /// A proof of Id t x y, where made is a term over the fields' variables, x is made at m0, y is made at m1, and p equates their codes.
    fn same(&self, o: &mut Out, fs: &[Field], k: &Kept, (t, x, made): (A, A, A), m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A) -> A {
        let recs: Vec<(V, usize, &[A])> = fs.iter().filter_map(|f| if let Field::Rec { v, fam, idx, .. } = f { Some((*v, *fam, &idx[..])) } else { None }).collect();
        let (n, blank) = (recs.len() + (k.all.n > 0) as usize, o.global("_", ""));
        let (mut qs, mut lets) = (vec![], vec![]);
        for i in 0..n {
            if i + 1 == n { qs.push(p); break }
            qs.push(o.call("same_fst", &self.tau, &[blank, blank, blank, blank, p]));
            let (r, w) = (o.call("same_snd", &self.tau, &[blank, blank, blank, blank, p]), o.new_var("p", 0));
            if i + 2 == n { p = r } else { lets.push((w, r)); p = o.var(w) }
        }
        let goal = |o: &mut Out, m: &Map<V, A>| { let y = subst(o, made, m); o.call("Id", &self.tau, &[t, x, y]) };
        // The motive quantifies over what depends on the kept fields: proofs, and recursive fields with their equations.
        let (mut moved, mut zs): (Set<V>, Vec<(A, V, A)>) = (k.vs.iter().copied().collect(), vec![]);
        let (mut m, mut known) = (m1.clone(), vec![]);
        for f in fs {
            let (v, ty) = match f { &Field::Proof(v, ty, ..) => (v, ty), Field::Rec { v, fam, idx, .. } => (*v, o.apps(self.heads[*fam], idx)), _ => continue };
            let moves = !moved.contains(&v) && o.variables(&[ty]).iter().any(|u| moved.contains(u));
            if moves {
                let z = o.new_var("h", 0);
                moved.insert(v);
                zs.push((m1[&v], z, ty));
                m.insert(v, o.var(z));
            }
            let Field::Rec { fam, idx, .. } = f else { continue };
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            args.extend([m1[&v], qs[n - recs.len() + known.len()]]);
            let mut e = o.apps(hyps[&v], &args);
            if moves {
                let (i, y, total, z) = (nest(o, idx), o.var(v), self.total(o, *fam), o.new_var("e", 0));
                let to = o.tuple(&[i, y]);
                let (from, own) = (subst(o, to, m0), o.new_var("own", 0));
                // The left end of the equation stays at m0.
                let hole = o.var(own);
                m.insert(own, from);
                zs.push((e, z, o.call("Id", &self.tau, &[total, hole, to])));
                e = o.var(z);
            }
            known.push(e);
        }
        let (mut at, mut steps) = (m.clone(), vec![]);
        for v in &k.vs { at.insert(*v, m0[v]); }
        for (i, &(v, fam, idx)) in recs.iter().enumerate() {
            let (to, mut e0, is) = (at[&v], known[i], idx.iter().map(|&a| subst(o, a, m0)).collect::<Vec<A>>());
            if !is.is_empty() { let l = nest(o, &is); e0 = self.refit(o, fam, "same_refit", l, m0[&v], to, e0) }
            let (u, e) = (o.new_var("u", 0), o.new_var("_", 0));
            let ux = o.var(u);
            at.insert(v, ux);
            let g = goal(o, &at);
            steps.push((o.apps(self.heads[fam], &is), m0[&v], o.lams(&[u, e], g), to, e0));
            at.insert(v, m0[&v]);
        }
        let mut r = o.call("same_refl", &self.tau, &[t, x]);
        for &(a, from, motive, to, e) in steps.iter().rev() { r = o.call("J", &format!("{}, {}", self.tau, self.tau), &[a, from, motive, r, to, e]) }
        if k.all.n > 0 {
            let (w, e) = (o.new_var("w", 0), o.new_var("_", 0));
            let wx = o.var(w);
            for (v, y) in k.vs.iter().zip(parts(o, wx, k.all.n)) { m.insert(*v, y); }
            let mut g = goal(o, &m);
            for &(_, z, ty) in zs.iter().rev() { let ty = subst(o, ty, &m); g = o.mk(AN::Pi(z, ty, g)) }
            let (motive, base) = (o.lams(&[w, e], g), o.lams(&zs.iter().map(|z| z.1).collect::<Vec<_>>(), r));
            let (from, to, ls) = (self.tuple(o, k, m0), self.tuple(o, k, m1), format!("{}, {}", k.all.lev, self.tau));
            let e = o.call("same_field", &ls, &[k.all.ty, k.all.code, from, to, qs[0]]);
            r = o.call("J", &ls, &[k.all.ty, from, motive, base, to, e]);
            for z in &zs { r = o.app(r, z.0) }
        }
        lets.iter().rev().fold(r, |r, &(w, e)| o.mk(AN::Let(w, blank, e, r)))
    }
}
fn by_paths(o: &mut Out, tau: &str, t: A, xs: [A; 2]) -> A { let f = o.global("by_paths", tau); let f = o.named(f, Mode::Implicit, "α", t); o.apps(f, &xs) }
/// New variables for vs: as variables, as terms, and as a substitution.
fn copies(o: &mut Out, vs: &[V]) -> (Vec<V>, Vec<A>, Map<V, A>) {
    let ws: Vec<V> = vs.iter().map(|&v| { let h = o.text(o.vars[v as usize].hint).to_string(); o.new_var(&h, 0) }).collect();
    let xs: Vec<A> = ws.iter().map(|&w| o.var(w)).collect();
    let m = vs.iter().copied().zip(xs.iter().copied()).collect();
    (ws, xs, m)
}

// Types

/// The predicate j at idx, as a Lean term: all predicates that are closed under the constructors hold at idx.
fn encoding(tr: &mut Tr, b: &Block, j: usize, idx: &[E]) -> E {
    let mut r = tr.cx.apps(b.fams[j].x, idx);
    for k in b.cons.iter().rev() { r = tr.cx.mk(Pi(k.ty, r)) }
    let xs: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    tr.cx.bind(Pi, &xs, r)
}
fn con_type(tr: &mut Tr, b: &Block, k: &Ctor) -> A {
    let r = tr.cx.apps(b.fams[k.fam].x, &k.idx);
    let r = tr.ty(r);
    pis(tr, &k.fields, r)
}
/// The constructor of the AnTT data type. The item's main part wraps it.
fn data_ctor(tr: &mut Tr, b: &Block, k: &Ctor) -> A { let i = item_at(tr, k.c, b.ls); let n = crate::base::item_name(i, "con"); tr.l.o.global(&n, "") }
fn type_takes(tr: &mut Tr, item: ItemId, s: &mut Sig) {
    let (c, ls) = tr.own(item);
    let np = ind(c).params;
    plain_indices(s, np, usize::MAX, true);
    let t = tr.cx.const_type(c, ls);
    let (xs, _) = tr.open_sig(t, s);
    let b = open_block(tr, c, ls, &xs[..np], xs.len() as u32 + 1);
    if b.class == Class::Data && b.fams.iter().any(|f| env().binders(decl(f.c).ty).len() < np + f.idx.len()) { fail!("ind", "a type in the block of {} doesn't have a written Π for each index", show(c)) }
    let mut terms: Vec<A> = b.ps.iter().map(|&x| tr.local_ty(x, false)).collect();
    for f in &b.fams { for &y in &f.idx { terms.push(tr.local_ty(y, false)) } }
    if b.class == Class::Pred { let e = encoding(tr, &b, 0, &b.fams[0].idx); terms.push(tr.val(e)) }
    else { for k in &b.cons { for &x in &k.fields { terms.push(tr.local_ty(x, false)) } if b.class == Class::Data { terms.push(con_type(tr, &b, k)) } } }
    let main = tr.codes_in(&b.ps, &terms);
    s.takes[..np].copy_from_slice(&main);
    if matches!(b.class, Class::Record | Class::Data) {
        for k in &b.cons {
            for f in fields_of(tr, &b, k) { match f { Field::Data(t) => terms.push(t.code), Field::Rec { ys, .. } => terms.extend(ys.iter().map(|y| y.code)), _ => {} } }
        }
        for f in &b.fams { let u = bundle(tr, &f.idx); if u.n > 0 { terms.push(u.code) } }
    }
    let all = tr.codes_in(&b.ps, &terms);
    s.coded_takes[..np].copy_from_slice(&all);
}
fn type_slots(tr: &mut Tr, item: ItemId) -> Vec<Slot> {
    let (c, ls) = tr.own(item);
