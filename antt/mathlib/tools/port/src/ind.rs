// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Inductive types: records, data types and impredicative predicates, with constructors, recursors and codes.
use crate::env::*;
use crate::fail;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class { Record, PropRecord, Data, Pred }
/// A type of the block; the local x stands for it at the parameters.
struct Fam { c: Name, x: E, idx: Vec<E>, sort: L }
#[derive(Clone)]
struct RecField { fam: usize, ys: Vec<E>, idx: Vec<E> }
/// ty: at the parameters, over the locals of the families.
struct Con { c: Name, fam: usize, ty: E, fields: Vec<E>, recs: Vec<Option<RecField>>, idx: Vec<E> }
struct Block { ls: Ls, ps: Vec<E>, fams: Vec<Fam>, cons: Vec<Con>, class: Class, top: u32 }

fn ind(c: Name) -> &'static Ind { if let Kind::Ind(i) = &decl(c).kind { i } else { fail!("ind", "{} is no inductive type", show(c)) } }
/// The label of field i of a structure.
pub fn label(item: ItemId, i: usize) -> String { crate::names::field(level::item_const(item).0, i) }

fn part_of_field(i: usize) -> &'static str {
    static PARTS: std::sync::LazyLock<Vec<String>> = std::sync::LazyLock::new(|| (0..64).map(|i| format!("proj{i}")).collect());
    &PARTS[i]
}
/// Field i of v : w, where w is a recursive structure at its parameters, and so no record.
pub fn project(tr: &mut Tr, v: A, w: E, i: usize) -> Option<A> {
    let (f, xs) = tr.cx.spine(w);
    let Const(c, ls) = tr.cx.n(f) else { return None };
    if ind(c).structure_like() { return None }
    let (u, s) = tr.use_sig(c, ls);
    let (g, t) = (tr.global(&u, part_of_field(i)), tr.cx.const_type(c, ls));
    let g = tr.telescope(g, t, &s, &s.takes, &xs, false).0;
    Some(tr.l.o.app(g, v))
}

/// The part of the module of a twin without η, at the parameters of its type w. first: a level in front.
pub fn made(tr: &mut Tr, w: E, part: &str, codes: bool, first: &str) -> Option<A> {
    let (f, xs) = tr.cx.spine(w);
    let Const(c, ls) = tr.cx.n(f) else { return None };
    crate::base::made(c)?;
    let (u, s) = tr.use_sig(c, ls);
    crate::base::made(u.item)?;
    if crate::base::view(u.item) {
        if matches!(part, "eta" | "mk") { return None }
        let here = decl(level::item_mask(tr.l.item).0).module;
        if let Some(p) = crate::inst::projection(c, 1).filter(|&p| part == "law" && crate::base::view_labels(u.item).is_some() && decl(p).module != here) {
            let ((u, s), t) = (tr.use_sig(p, ls), tr.cx.const_type(p, ls));
            let g = tr.global(&u, "main");
            return Some(tr.telescope(g, t, &s, &s.takes, &xs, false).0)
        }
        if let Some(own) = ["store", "law"].into_iter().find(|&p| p == part) { let (g, t) = (tr.global(&u, own), tr.cx.const_type(c, ls)); return Some(tr.telescope(g, t, &s, &vec![false; xs.len()], &xs, true).0) }
    }
    let part = part.trim_start_matches('.');
    let (g, t) = (tr.l.o.global(&crate::base::made_name(c, part), &[first, &u.alevels].into_iter().filter(|l| !l.is_empty()).collect::<Vec<_>>().join(", ")), tr.cx.const_type(c, ls));
    Some(tr.telescope(g, t, &s, &vec![codes; xs.len()], &xs, true).0)
}

/// The member of a view with this datum and this stored law.
pub fn viewed(tr: &mut Tr, t: ItemId, x: A, h: A) -> A { match crate::base::view_labels(t) { Some(l) => record(tr, &l.map(String::from), &[x, h]), None => tr.l.o.tuple(&[x, h]) } }
/// A predicate whose code is the truth of a data family: its recursive premises are finitary, and it eliminates into Prop alone.
pub fn as_data(c: Name) -> bool {
    let Kind::Ind(i) = &decl(c).kind else { return false };
    !i.reflexive && i.nested == 0 && env().former(decl(c).ty) != Some(true) && crate::base::all(c).is_empty() && crate::base::twin(c).is_none()
        && find(&format!("{}.rec", show(c))).is_some_and(|r| decl(r).levels.len() == decl(c).levels.len())
}

/// Proofs take such a predicate apart by its family's elim, through the parts open and close.
pub fn by_family(c: Name) -> bool {
    as_data(c) && ind(c).all.len() == 1 && env().former(decl(c).ty) == Some(false)
}
/// For each constructor of the family, the tags of its fields; None for a recursive one.
pub fn family_tags(tr: &mut Tr, item: ItemId) -> Option<Vec<Vec<Option<u32>>>> {
    let s = tr.sig(item);
    tr.apart(|tr| {
        let (c, ls) = tr.own(item);
        let t = tr.cx.const_type(c, ls);
        let (xs, _) = tr.open_sig(t, &s);
        let b = open_block(tr, c, ls, &xs[..ind(c).params], xs.len() as u32 + 1);
        b.cons.iter().map(|k| k.fields.iter().zip(&k.recs).map(|(&x, r)| r.is_none().then(|| tr.cx.tag(x))).collect()).collect()
    }).ok()
}

/// a with terms for variables. The terms' variables are bound by no binder of a whose scope names the keys.
pub fn subst(o: &mut Out, a: A, m: &Map<V, A>) -> A {
    o.replaced.extend(m.keys());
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
            AN::App(f, x) => {
                let (g, x) = (go(o, f, m, seen), go(o, x, m, seen));
                AN::App(g, x)
            }
            AN::Named(f, k, s, x) => { let f = go(o, f, m, seen); AN::Named(f, k, s, go(o, x, m, seen)) }
            AN::Lam(v, b) => AN::Lam(v, under(o, v, b, m, seen)),
            AN::Pi(k, v, t, b) => { let t = go(o, t, m, seen); AN::Pi(k, v, t, under(o, v, b, m, seen)) }
            AN::Sigma(v, t, b) => { let t = go(o, t, m, seen); AN::Sigma(v, t, under(o, v, b, m, seen)) }
            AN::Let(v, t, e, b) => { let t = if t == NONE { t } else { go(o, t, m, seen) }; let e = go(o, e, m, seen); AN::Let(v, t, e, under(o, v, b, m, seen)) }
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
            AN::Raw(s, xs) => AN::Raw(s, list(o, xs, m, seen)),
            AN::Mark(k, e) => AN::Mark(k, go(o, e, m, seen)),
            AN::TLam(v, t, b) => { let t = go(o, t, m, seen); AN::TLam(v, t, under(o, v, b, m, seen)) }
            n => n,
        };
        let r = o.mk(n);
        seen.insert(a, r);
        r
    }
    if m.is_empty() { a } else { go(o, a, m, &mut Map::default()) }
}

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
                Some(k) => { if ys.len() < np { fail!("ind", "a type lacks its parameters") } (xs[k], np) }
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
/// The type of c behind its parameters.
fn at_params(tr: &mut Tr, c: Name, ls: Ls, ps: &[E]) -> E {
    let mut t = tr.cx.const_type(c, ls);
    for _ in ps { let Pi(_, b) = tr.cx.n(t) else { fail!("ind", "hidden parameters") }; t = b }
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
fn open_block(tr: &mut Tr, t: Name, ls: Ls, ps: &[E], base: u32) -> Block {
    let all = &ind(t).all;
    let m = all.len() as u32;
    let (mut fams, mut top) = (vec![], base + m);
    for (j, &c) in all.iter().enumerate() {
        let (mut r, mut idx) = (at_params(tr, c, ls, ps), vec![]);
        let sort = loop {
            match tr.cx.n(r) {
                Pi(a, b) => { let g = tr.first_tag(a); let y = local_at(tr, r, top, a, g); top = tr.cx.level(y) + 1; idx.push(y); r = tr.cx.inst(b, &[y]) }
                Sort(l) => break l,
                _ => { let w = tr.cx.whnf(r); if w == r { fail!("ind", "no sort") } r = w }
            }
        };
        let ty = tr.cx.bind(Pi, &idx, r);
        let x = tr.cx.local(base + j as u32, ty, if tr.cx.is_zero(sort) { DATA } else { UNBUNDLED });
        fams.push(Fam { c, x, idx, sort });
    }
    let prop = tr.cx.is_zero(fams[0].sort);
    let xs: Vec<E> = fams.iter().map(|f| f.x).collect();
    let like = ind(t).structure_like();
    let (mut cons, mut proofs) = (vec![], true);
    for (j, &c) in all.iter().enumerate() {
        for &k in &ind(c).ctors {
            let ty = at_params(tr, k, ls, ps);
            let ty = replace(&mut tr.cx, ty, all, ps.len(), &xs, &mut Map::default());
            let (mut r, mut fields, mut recs) = (ty, vec![], vec![]);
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
                        if w == u { fail!("nested", "{}", show(k)) }
                        u = w;
                    }
                    if !prop { a = tr.cx.bind(Pi, &ys, u) }
                }
                let proof = tr.cx.is_prop(a);
                proofs &= proof;
                let g = if !proof { DATA } else if prop && as_data(t) { proof_tag(if rec.is_some() { EL } else { tr.shape_of(a, Style::Native, false) }) } else if prop && !like { proof_tag(EL) } else { proof_tag(tr.stored_shape(a, Some(fams[0].sort), like)) };
                let x = local_at(tr, r, top, a, g);
                top = tr.cx.level(x) + 1;
                if let Some(f) = &rec { top = top.max(tr.cx.above(&f.ys)) }
                fields.push(x);
                recs.push(rec);
                r = tr.cx.inst(b, &[x]);
            }
            cons.push(Con { c: k, fam: j, ty, fields, recs, idx: tr.cx.spine(r).1 });
        }
    }
    let class = match (prop, like) { (false, true) => Class::Record, (false, false) => Class::Data, (true, true) if proofs && !as_data(t) => Class::PropRecord, _ => Class::Pred };
    Block { ls, ps: ps.to_vec(), fams, cons, class, top }
}
fn item_at(tr: &mut Tr, c: Name, ls: Ls) -> ItemId { level::resolve(&mut tr.cx, c, ls).item }
fn new_var(tr: &mut Tr, hint: &str) -> (V, A) { let v = tr.l.o.new_var(hint, 0); (v, tr.l.o.var(v)) }
fn slot(item: ItemId, name: String, kind: &'static str, binders: Vec<Binder>, result: A, body: Body) -> Slot {
    Slot { name, lean: show(level::item_const(item).0).into(), kind, levels: level::level_params(item), binders, result, body, abbrev: false, instance: false, unfolding: vec![], mutual: 0 }
}
fn pis(tr: &mut Tr, xs: &[E], mut r: A) -> A {
    for &x in xs.iter().rev() { let (t, v) = (tr.local_ty(x, false), tr.v(x, false)); r = tr.l.o.mk(AN::Pi(Mode::Explicit, v, t, r)) }
    r
}
fn vars(tr: &mut Tr, xs: &[E]) -> Vec<V> { xs.iter().map(|&x| tr.v(x, false)).collect() }
fn record(tr: &mut Tr, labels: &[String], xs: &[A]) -> A {
    let ls: Vec<Sym> = labels.iter().map(|l| tr.l.o.sym(l)).collect();
    let (ls, xs) = (tr.l.o.list(&ls), tr.l.o.list(xs));
    tr.l.o.mk(AN::Record(ls, xs))
}
/// Indices are first-class, and explicit if asked.
fn plain_indices(s: &mut Sig, from: usize, to: usize, explicit: bool) {
    for i in from..to.min(s.params.len()) {
        let p = &mut s.params[i];
        if explicit { p.mode = Mode::Explicit }
        p.kind = if let PK::Proof(_) = p.kind { PK::Proof(EL) } else { PK::Data };
        s.takes[i] = false;
        s.coded_takes[i] = false;
    }
}
/// Π into El, with El for bound proofs.
fn flat_shape(tr: &mut Tr, t: E) -> Sh {
    let Pi(a, b) = tr.cx.n(t) else { return EL };
    let d = tr.cx.is_prop(a).then_some(EL);
    let x = tr.fresh(t, a, DATA, &[t]);
    let b = tr.cx.inst(b, &[x]);
    let c = flat_shape(tr, b);
    tr.sh(Shape::Pi(d, c))
}

// Codes

/// A type with its code and level, over the variables of the fields.
#[derive(Clone)]
struct Ty { v: V, ty: A, code: A, lev: String, sort: L }
#[derive(Clone)]
enum FieldA { Data(Ty), Law(V, A, L, String), Rec { v: V, fam: usize, ys: Vec<Ty>, idx: Vec<A> } }
impl FieldA { fn v(&self) -> V { match self { FieldA::Data(t) => t.v, FieldA::Law(v, ..) | FieldA::Rec { v, .. } => *v } } }
fn coded_ty(tr: &mut Tr, x: E) -> Ty { let t = tr.cx.local_type(x); Ty { v: tr.v(x, false), ty: tr.ty(t), code: tr.code(t), lev: tr.alev(t), sort: data_sort(tr, t) } }
/// The sort of t, and 1 for a proposition.
fn data_sort(tr: &mut Tr, t: E) -> L { let l = tr.cx.sort_of(t); if tr.cx.is_zero(l) { tr.cx.lsucc(l) } else { l } }
/// The indices of x at idx, as terms.
fn index_terms(tr: &mut Tr, x: E, idx: &[E]) -> Vec<A> {
    let e = tr.cx.apps(x, idx);
    let (mut a, mut r) = (tr.ty(e), vec![]);
    while let AN::App(f, y) = tr.l.o.n(a) { r.push(y); a = f }
    r.reverse();
    r
}
fn fields_of(tr: &mut Tr, b: &Block, k: &Con) -> Vec<FieldA> {
    k.fields.iter().zip(&k.recs).map(|(&x, r)| match r {
        Some(r) => FieldA::Rec { v: tr.v(x, false), fam: r.fam, ys: r.ys.iter().map(|&y| coded_ty(tr, y)).collect(), idx: index_terms(tr, b.fams[r.fam].x, &r.idx) },
        None if tr.cx.tag(x) > 1 => { let (l, lev) = law_level(tr, x); FieldA::Law(tr.v(x, false), tr.local_ty(x, false), l, lev) }
        None => FieldA::Data(coded_ty(tr, x)),
    }).collect()
}
/// The indices of a family as one type.
struct Bundle { ty: A, code: A, lev: String, n: usize }
fn bundle(tr: &mut Tr, idx: &[E]) -> Bundle {
    let ts: Vec<Ty> = idx.iter().map(|&y| coded_ty(tr, y)).collect();
    sigma(tr, &ts)
}
fn sigma(tr: &mut Tr, ts: &[Ty]) -> Bundle {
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
fn nest(o: &mut Out, xs: &[A]) -> A { let (&l, r) = xs.split_last().unwrap(); r.iter().rev().fold(l, |t, &x| o.tuple(&[x, t])) }
fn parts(o: &mut Out, mut w: A, n: usize) -> Vec<A> {
    let mut r = vec![];
    for k in 0..n { if k + 1 == n { r.push(w) } else { r.push(o.proj(w, "0")); w = o.proj(w, "1") } }
    r
}
struct Codes { tau: String, above: String, heads: Vec<A>, bundles: Vec<Bundle>, i: (V, A) }
impl Codes {
    /// The code of the fields, which m gives; hyps has the codes below the recursive ones.
    fn chain(&self, o: &mut Out, fs: &[FieldA], m: &Map<V, A>, hyps: &Map<V, A>) -> A {
        let mut xs = vec![];
        for f in fs {
            match f {
                FieldA::Law(..) => {}
                FieldA::Data(t) => {
                    let x = o.var(t.v);
                    let r = o.call("ind_field", &format!("{}, {}", t.lev, self.tau), &[t.ty, t.code, x]);
                    xs.push(subst(o, r, m))
                }
                FieldA::Rec { v, ys, .. } => {
                    let vs: Vec<A> = ys.iter().map(|y| o.var(y.v)).collect();
                    let mut r = o.apps(hyps[v], &vs);
                    for y in ys.iter().rev() { let g = o.lam(y.v, r); r = o.call("ind_branches", &format!("{}, {}", y.lev, self.tau), &[y.ty, y.code, g]) }
                    xs.push(subst(o, r, m))
                }
            }
        }
        let Some((&l, r)) = xs.split_last() else { return o.global("ind_nil", &self.tau) };
        r.iter().rev().fold(l, |t, &x| o.call("ind_pair", &self.tau, &[x, t]))
    }
    fn line(&self, o: &mut Out, a: A, m: &Map<V, A>) -> A { let a = subst(o, a, m); o.lam(self.i.0, a) }
    fn family(&self, o: &mut Out, j: usize) -> (V, A) {
        let w = o.new_var("w", 0);
        let x = o.var(w);
        let ps = parts(o, x, self.bundles[j].n);
        (w, o.apps(self.heads[j], &ps))
    }
    fn total(&self, o: &mut Out, j: usize) -> A { let (w, f) = self.family(o, j); o.mk(AN::Sigma(w, self.bundles[j].ty, f)) }
    fn refit(&self, o: &mut Out, j: usize, line: A, x: A, y: A, e: A) -> A { self.fiber(o, j, "ind_refit", line, x, y, e) }
    fn fiber(&self, o: &mut Out, j: usize, by: &str, line: A, x: A, y: A, e: A) -> A {
        let (b, (w, f)) = (&self.bundles[j], self.family(o, j));
        let f = o.lam(w, f);
        o.call(by, &format!("{}, {}", b.lev, self.tau), &[b.ty, b.code, f, line, x, y, e])
    }
    /// The path between two recursive fields, below their binders from k on.
    fn below(&self, o: &mut Out, f: &FieldA, k: usize, (x, y, hyp, q): (A, A, A, A), mi: &Map<V, A>, m1: &Map<V, A>) -> A {
        let FieldA::Rec { fam, ys, idx, .. } = f else { unreachable!() };
        if k == ys.len() {
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            args.extend([y, q]);
            let r = o.apps(hyp, &args);
            if idx.is_empty() { return r }
            let l = nest(o, idx);
            let l = self.line(o, l, mi);
            return self.refit(o, *fam, l, x, y, r);
        }
        let t = &ys[k];
        let mut rest = o.apps(self.heads[*fam], idx);
        for z in ys[k + 1..].iter().rev() { rest = o.mk(AN::Pi(Mode::Explicit, z.v, z.ty, rest)) }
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
    /// From p, an equation of two chains, the path that 'end' makes of the fields' lines.
    fn paths(&self, o: &mut Out, fs: &[FieldA], m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A, end: impl FnOnce(&mut Out, &Map<V, A>) -> A) -> A {
        let (mut mi, mut lets): (Map<V, A>, Vec<(V, A)>) = Default::default();
        let mut left = fs.iter().filter(|f| !matches!(f, FieldA::Law(..))).count();
        for f in fs {
            let v = f.v();
            let (x, y) = (m0.get(&v).copied().unwrap_or_else(|| o.var(v)), m1[&v]);
            let e = if let FieldA::Law(_, t, _, lev) = f {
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
                if let FieldA::Data(t) = f {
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
    /// What the code tells apart: x at is and y at js, of the family j.
    fn goal(&self, o: &mut Out, j: usize, vcode: A, trees: bool, (is, x): (&[A], A), (js, y): (&[A], A)) -> A {
        let (u, a, b) = (o.global("V⁰", &self.tau), o.apps(vcode, is), o.apps(vcode, js));
        let (a, b) = (o.app(a, x), o.app(b, y));
        let mut from = o.call("Path", &self.above, &[u, a, b]);
        if trees { from = o.call("Prf", &self.above, &[from]) }
        let to = if is.is_empty() { o.call(if trees { "Id" } else { "Path" }, &self.tau, &[self.heads[j], x, y]) } else {
            let (t, i, k) = (self.total(o, j), nest(o, is), nest(o, js));
            let (x, y) = (o.tuple(&[i, x]), o.tuple(&[k, y]));
            o.call(if trees { "Id" } else { "Path" }, &self.tau, &[t, x, y])
        };
        let v = o.blank();
        o.mk(AN::Pi(Mode::Explicit, v, from, to))
    }
}
/// Can a closed tree of constructors have this type? Then its code's inj computes.
fn has_trees(tr: &mut Tr, c: Name) -> bool {
    static KNOWN: std::sync::LazyLock<std::sync::Mutex<Map<Name, bool>>> = std::sync::LazyLock::new(Default::default);
    let d = ind(c);
    if d.reflexive { return false }
    if !d.structure_like() { return true }
    if let Some(&r) = KNOWN.lock().unwrap().get(&c) { return r }
    if !tr.cx.side { return tr.aside(|t| has_trees(t, c)).unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f))) }
    let (_, ls) = tr.own(d.ctors[0]);
    let t = tr.cx.const_type(d.ctors[0], ls);
    let (xs, _) = tr.cx.open_pis(t, 1, usize::MAX);
    let r = xs[d.params..].iter().all(|&x| {
        let t = tr.cx.local_type(x);
        if tr.cx.is_prop(t) { return true }
        let w = tr.cx.quiet(|cx| cx.whnf(t));
        match tr.cx.n(tr.cx.head(w)) {
            Pi(..) | Sort(_) => false,
            Const(k, _) => match decl(k).kind { Kind::Ind(_) => has_trees(tr, k), Kind::Quot | Kind::Axiom | Kind::Opaque(_) => false, _ => true },
            _ => true,
        }
    });
    KNOWN.lock().unwrap().insert(c, r);
    r
}
/// The fields of a constructor for an inj that computes: those that go into one Σ-type, which are the data and the proofs that they name.
struct Kept { vs: Vec<V>, all: Bundle }
fn kept(tr: &mut Tr, fs: &[FieldA]) -> Kept {
    let (mut ts, mut named): (Vec<Ty>, Set<V>) = Default::default();
    for f in fs.iter().rev() {
        let t = match f {
            FieldA::Data(t) => t.clone(),
            &FieldA::Law(v, ty, sort, ref lev) if named.contains(&v) => {
                let o = &mut tr.l.o;
                let (a, b) = (o.new_var("a", 0), o.new_var("_", 0));
                let x = o.var(a);
                let h = o.call("same_refl", lev, &[ty, x]);
                let h = o.lams(&[a, b], h);
                Ty { v, ty, code: o.call("same_law", lev, &[ty, h]), lev: lev.clone(), sort }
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
    fn tree_chain(&self, o: &mut Out, fs: &[FieldA], k: &Kept, m: &Map<V, A>, hyps: &Map<V, A>) -> A {
        let mut xs = vec![];
        if k.all.n > 0 { let t = self.tuple(o, k, m); xs.push(o.call("ind_field", &format!("{}, {}", k.all.lev, self.tau), &[k.all.ty, k.all.code, t])) }
        xs.extend(fs.iter().filter_map(|f| hyps.get(&f.v())));
        let Some((&l, r)) = xs.split_last() else { return o.global("ind_nil", &self.tau) };
        r.iter().rev().fold(l, |t, &x| o.call("ind_pair", &self.tau, &[x, t]))
    }
    /// Id t x (made at m1), where x is 'made' at m0 and p equates their chains.
    fn same(&self, o: &mut Out, fs: &[FieldA], k: &Kept, (t, x, made): (A, A, A), m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A) -> A {
        let recs: Vec<(V, usize, &[A])> = fs.iter().filter_map(|f| if let FieldA::Rec { v, fam, idx, .. } = f { Some((*v, *fam, &idx[..])) } else { None }).collect();
        let (n, blank) = (recs.len() + (k.all.n > 0) as usize, o.global("_", ""));
        let (mut qs, mut lets) = (vec![], vec![]);
        for i in 0..n {
            if i + 1 == n { qs.push(p); break }
            qs.push(o.call("first_of", "", &[p]));
            let (r, w) = (o.call("rest_of", "", &[p]), o.new_var("p", 0));
            if i + 2 == n { p = r } else { lets.push((w, r)); p = o.var(w) }
        }
        let goal = |o: &mut Out, m: &Map<V, A>| { let y = subst(o, made, m); o.call("Id", &self.tau, &[t, x, y]) };
        // what moves with the kept fields: proofs, and recursive fields with what is known of them
        let (mut moved, mut zs): (Set<V>, Vec<(A, V, A)>) = (k.vs.iter().copied().collect(), vec![]);
        let (mut m, mut known) = (m1.clone(), vec![]);
        for f in fs {
            let (v, ty) = match f { &FieldA::Law(v, ty, ..) => (v, ty), FieldA::Rec { v, fam, idx, .. } => (*v, o.apps(self.heads[*fam], idx)), _ => continue };
            let moves = !moved.contains(&v) && o.variables(&[ty]).iter().any(|u| moved.contains(u));
            if moves {
                let z = o.new_var("h", 0);
                moved.insert(v);
                zs.push((m1[&v], z, ty));
                m.insert(v, o.var(z));
            }
            let FieldA::Rec { fam, idx, .. } = f else { continue };
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            args.extend([m1[&v], qs[n - recs.len() + known.len()]]);
            let mut e = o.apps(hyps[&v], &args);
            if moves {
                let (i, y, total, z) = (nest(o, idx), o.var(v), self.total(o, *fam), o.new_var("e", 0));
                let to = o.tuple(&[i, y]);
                let (from, own) = (subst(o, to, m0), o.new_var("own", 0));
                // the left end stays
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
            if !is.is_empty() { let l = nest(o, &is); e0 = self.fiber(o, fam, "same_refit", l, m0[&v], to, e0) }
            let (u, e) = (o.new_var("u", 0), o.new_var("_", 0));
            let ux = o.var(u);
            at.insert(v, ux);
            let g = goal(o, &at);
            steps.push((o.apps(self.heads[fam], &is), m0[&v], o.lams(&[u, e], g), to, e0));
            at.insert(v, m0[&v]);
        }
        let mut r = o.raw("c Id.refl", &[]);
        for &(a, from, motive, to, e) in steps.iter().rev() { r = o.call("J", &format!("{}, {}", self.tau, self.tau), &[a, from, motive, r, to, e]) }
        if k.all.n > 0 {
            let (w, e) = (o.new_var("w", 0), o.new_var("_", 0));
            let wx = o.var(w);
            for (v, y) in k.vs.iter().zip(parts(o, wx, k.all.n)) { m.insert(*v, y); }
            let mut g = goal(o, &m);
            for &(_, z, ty) in zs.iter().rev() { let ty = subst(o, ty, &m); g = o.mk(AN::Pi(Mode::Explicit, z, ty, g)) }
            let (motive, base) = (o.lams(&[w, e], g), o.lams(&zs.iter().map(|z| z.1).collect::<Vec<_>>(), r));
            let (from, to, ls) = (self.tuple(o, k, m0), self.tuple(o, k, m1), format!("{}, {}", k.all.lev, self.tau));
            let e = o.call("leaf_inj", "", &[qs[0]]);
            r = o.call("J", &ls, &[k.all.ty, from, motive, base, to, e]);
            for z in &zs { r = o.app(r, z.0) }
        }
        lets.iter().rev().fold(r, |r, &(w, e)| o.mk(AN::Let(w, blank, e, r)))
    }
}
fn law_level(tr: &mut Tr, x: E) -> (L, String) {
    let (s, p, z) = (tr.cx.tag(x) - 2, tr.cx.local_type(x), tr.cx.lzero());
    (tr.form_sort(s, p).unwrap_or_else(|| tr.cx.lsucc(z)), tr.form_lev(s, p))
}
fn by_paths(o: &mut Out, tau: &str, t: A, xs: [A; 2]) -> A { let f = o.global("by_paths", tau); let f = o.named(f, Mode::Implicit, "α", t); o.apps(f, &xs) }
fn copies(o: &mut Out, vs: &[V]) -> (Vec<V>, Vec<A>, Map<V, A>) {
    let ws: Vec<V> = vs.iter().map(|&v| { let h = o.text(o.vars[v as usize].hint).to_string(); o.new_var(&h, 0) }).collect();
    let xs: Vec<A> = ws.iter().map(|&w| o.var(w)).collect();
    let m = vs.iter().copied().zip(xs.iter().copied()).collect();
    (ws, xs, m)
}

/// The readable code of a record: an exact term whose inj computes; the short text goes to rterms.
fn short_code(tr: &mut Tr, b: &Block, cs: &Codes, fs: &[FieldA], labels: &[String], name: &str) -> A {
    let (refl, blank, any) = (tr.l.o.raw("c Id.refl", &[]), tr.l.o.blank(), tr.l.o.global("_", ""));
    if fs.iter().all(|f| matches!(f, FieldA::Law(..))) {
        let o = &mut tr.l.o;
        let (f, h) = (o.global("by_law", &cs.tau), o.lams(&[blank, blank], refl));
        let f = o.named(f, Mode::Implicit, "P", cs.heads[0]);
        let r = o.app(f, h);
        tr.l.rterms.insert(name.into(), r);
        return r;
    }
    let ts: Vec<Ty> = fs.iter().zip(&b.cons[0].fields).map(|(f, &x)| match f {
        FieldA::Data(t) => t.clone(),
        &FieldA::Law(v, ty, sort, ref lev) => {
            let p = tr.cx.local_type(x);
            let (h, xs) = tr.cx.spine(p);
            let code = if tr.cx.tag(x) == proof_tag(EL) { Some(tr.code(p)) } else if let (Const(c, ls), Shape::Rec) = (tr.cx.n(h), tr.shape(tr.cx.tag(x) - 2)) { crate::rec::instance(tr, c, ls, &xs, "coded") } else { None };
            let code = code.unwrap_or_else(|| { let o = &mut tr.l.o; let (f, h) = (o.global("by_law", lev), o.lams(&[blank, blank], refl)); let f = o.named(f, Mode::Implicit, "P", ty); o.app(f, h) });
            Ty { v, ty, code, lev: lev.clone(), sort }
        }
        FieldA::Rec { .. } => unreachable!(),
    }).collect();
    let all = sigma(tr, &ts);
    let ((s, sx), (t, tx)) = (new_var(tr, "s"), new_var(tr, "t"));
    let xs: Vec<A> = labels.iter().map(|l| tr.l.o.proj(sx, l)).collect();
    let (to, ys) = (nest(&mut tr.l.o, &xs), parts(&mut tr.l.o, tx, ts.len()));
    let from = record(tr, labels, &ys);
    let o = &mut tr.l.o;
    let shape = (1..ts.len()).fold(any, |r, _| o.mk(AN::Sigma(blank, any, r)));
    let [exact, short] = [all.ty, shape].map(|ty| {
        let f = o.global("by_fields", &format!("{}, {}", all.lev, cs.tau));
        let f = o.named(f, Mode::Implicit, "R", cs.heads[0]);
        let xs = [ty, o.lam(s, to), o.lam(t, from), o.lam(blank, refl)];
        let f = o.apps(f, &xs);
        o.named(f, Mode::Inst, "c", all.code)
    });
    let mut short = short;
    if !has_trees(tr, b.fams[0].c) {
        let mut named = vec!["codes".to_string()];
        let codes: Vec<A> = fs.iter().filter_map(|f| if let FieldA::Data(t) = f { Some(t.code) } else { None }).collect();
        crate::rec::code_names(tr, &codes, &mut named, 4);
        let o = &mut tr.l.o;
        let xs: Vec<A> = named.iter().map(|n| o.global(n, "")).collect();
        let h = o.raw(&if xs.len() == 1 { "c hlevel $g".into() } else { format!("c hlevel ({})", vec!["$g"; xs.len()].join(", ")) }, &xs);
        short = if all.lev == cs.tau { h } else { let AN::Named(f, m, c, _) = o.n(short) else { unreachable!() }; o.mk(AN::Named(f, m, c, h)) };
    }
    tr.l.rterms.insert(name.into(), short);
    exact
}

// Types

/// The impredicative reading of the family j at idx.
fn encoding(tr: &mut Tr, b: &Block, j: usize, idx: &[E]) -> E {
    let mut r = tr.cx.apps(b.fams[j].x, idx);
    for k in b.cons.iter().rev() { r = tr.cx.mk(Pi(k.ty, r)) }
    let xs: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    let r = tr.cx.bind(Pi, &xs, r);
    if let Some(&p) = env().ids.get("P") { tr.cx.binder.insert(r, (p, Bi::Explicit)); }
    r
}
/// The library's family at the explicit arguments; a relation goes in as its proofs.
fn family(tr: &mut Tr, name: &str, xs: &[E], s: &Sig) -> A {
    let top = xs.len() as u32 + 1;
    let ys: Vec<A> = xs.iter().zip(&s.params).filter(|x| x.1.mode == Mode::Explicit).map(|(&x, _)| {
        let t = tr.cx.local_type(x);
        let (zs, r) = open_tagged(tr, t, usize::MAX, top, &mut |_, _, _| DATA);
        if !matches!(tr.cx.n(r), Sort(_)) { return tr.var(x, false) }
        let e = tr.cx.apps(x, &zs);
        let (e, vs) = (tr.ty(e), vars(tr, &zs));
        tr.l.o.lams(&vs, e)
    }).collect();
    tr.l.o.call(name, "", &ys)
}
fn con_type(tr: &mut Tr, b: &Block, k: &Con) -> A {
    let r = tr.cx.apps(b.fams[k.fam].x, &k.idx);
    let r = tr.ty(r);
    pis(tr, &k.fields, r)
}
/// The family of a predicate, at the parameters; bare: inside its declaration.
fn family_head(tr: &mut Tr, b: &Block, j: usize, bare: bool) -> A {
    let c = b.fams[j].c;
    let (u, s) = tr.use_sig(c, b.ls);
    let n = tr.name(u.item, "data");
    let (g, t) = (tr.l.o.global(&n, if bare { "" } else { &u.alevels }), tr.cx.const_type(c, b.ls));
    tr.telescope(g, t, &s, &s.takes, &b.ps, false).0
}
/// The indices of the predicate x at idx, as terms.
fn index_values(tr: &mut Tr, x: E, idx: &[E]) -> Vec<A> {
    let e = tr.cx.apps(x, idx);
    let (mut a, mut r) = (tr.val(e), vec![]);
    while let AN::App(f, y) = tr.l.o.n(a) { r.push(y); a = f }
    r.reverse();
    r
}
fn family_level(tr: &mut Tr, b: &Block) -> String {
    let z = tr.cx.lzero();
    let mut l = tr.cx.lsucc(z);
    let fields = b.cons.iter().flat_map(|k| k.fields.iter().zip(&k.recs).filter(|x| x.1.is_none()).map(|x| *x.0));
    for x in b.fams.iter().flat_map(|f| f.idx.iter().copied()).chain(fields).collect::<Vec<E>>() {
        let k = if tr.cx.tag(x) > 1 { law_level(tr, x).0 } else { let t = tr.cx.local_type(x); data_sort(tr, t) };
        l = tr.cx.lmk(LN::Max(l, k));
    }
    level::alevel(&tr.cx, l)
}
/// The type of a constructor of a predicate's family.
fn family_con(tr: &mut Tr, b: &Block, k: &Con, heads: &[A]) -> A {
    let is = index_values(tr, b.fams[k.fam].x, &k.idx);
    let mut r = tr.l.o.apps(heads[k.fam], &is);
    for (&x, f) in k.fields.iter().zip(&k.recs).rev() {
        let t = match f { Some(f) => { let is = index_values(tr, b.fams[f.fam].x, &f.idx); tr.l.o.apps(heads[f.fam], &is) } None => tr.local_ty(x, false) };
        let v = tr.v(x, false);
        r = tr.l.o.mk(AN::Pi(Mode::Explicit, v, t, r));
    }
    r
}
fn implicit(o: &mut Out, f: &str, levels: &str, xs: &[(&str, A)]) -> A { let f = o.global(f, levels); xs.iter().fold(f, |f, x| o.named(f, Mode::Implicit, x.0, x.1)) }
fn raw_con(tr: &mut Tr, b: &Block, k: &Con) -> A { let i = item_at(tr, k.c, b.ls); let n = crate::base::item_name(i, "con"); tr.l.o.global(&n, "") }
fn type_takes(tr: &mut Tr, item: ItemId, s: &mut Sig) {
    let (c, ls) = tr.own(item);
    let np = ind(c).params;
    plain_indices(s, np, usize::MAX, true);
    let t = tr.cx.const_type(c, ls);
    let (xs, _) = tr.open_sig(t, s);
    let b = open_block(tr, c, ls, &xs[..np], xs.len() as u32 + 1);
    if b.class == Class::Data && b.fams.iter().any(|f| env().binders(decl(f.c).ty).len() < np + f.idx.len()) { fail!("ind", "hidden indices") }
    let mut terms: Vec<A> = b.ps.iter().map(|&x| tr.local_ty(x, false)).collect();
    for f in &b.fams { for &y in &f.idx { terms.push(tr.local_ty(y, false)) } }
    if b.class == Class::Pred && as_data(c) {
        let heads: Vec<A> = b.fams.iter().map(|f| tr.var(f.x, false)).collect();
        for k in &b.cons { terms.push(family_con(tr, &b, k, &heads)) }
        if light(c) { s.form = false }
    } else if b.class == Class::Pred { let e = encoding(tr, &b, 0, &b.fams[0].idx); terms.push(tr.val(e)) }
    else { for k in &b.cons { for &x in &k.fields { terms.push(tr.local_ty(x, false)) } if b.class == Class::Data { terms.push(con_type(tr, &b, k)) } } }
    let main = tr.codes_in(&b.ps, &terms);
    s.takes[..np].copy_from_slice(&main);
    if matches!(b.class, Class::Record | Class::Data) {
        for k in &b.cons {
            for f in fields_of(tr, &b, k) { match f { FieldA::Data(t) => terms.push(t.code), FieldA::Rec { ys, .. } => terms.extend(ys.iter().map(|y| y.code)), _ => {} } }
        }
        for f in &b.fams { let u = bundle(tr, &f.idx); if u.n > 0 { terms.push(u.code) } }
    }
    let all = tr.codes_in(&b.ps, &terms);
    s.coded_takes[..np].copy_from_slice(&all);
}
fn type_slots(tr: &mut Tr, item: ItemId) -> Vec<Slot> {
    let (c, ls) = tr.own(item);
    let d = ind(c);
    if d.all[0] != c { let i = item_at(tr, d.all[0], ls); tr.name(i, "main"); return vec![] }
    let items: Vec<ItemId> = d.all.iter().map(|&t| item_at(tr, t, ls)).collect();
    let sigs: Vec<_> = items.iter().map(|&i| tr.sig(i)).collect();
    let opened: Vec<(Vec<E>, E)> = d.all.iter().zip(&sigs).map(|(&t, s)| { let t = tr.cx.const_type(t, ls); tr.open_sig(t, s) }).collect();
    let base = opened.iter().map(|x| x.0.len()).max().unwrap() as u32 + 1;
    let b = open_block(tr, c, ls, &opened[0].0[..d.params], base);
    let name = |i: ItemId, p: &str| crate::base::item_name(i, p);
    let levels = level::level_params(item).join(", ");
    let mut r = vec![];
    // the head of a part at the parameters
    let at = |tr: &mut Tr, j: usize, part: &str, levels: &str, coded: bool| -> (Vec<Binder>, A) {
        let s = &sigs[j];
        let bs = tr.binders(&b.ps, s, if coded { &s.coded_takes } else { &s.takes }, coded);
        let f = tr.l.o.global(&name(items[j], part), levels);
        let f = tr.at_vars(f, &bs);
        (bs, f)
    };
    if matches!(b.class, Class::PropRecord | Class::Pred) {
        let data = as_data(c).then(|| family_level(tr, &b));
        if let Some(l) = &data {
            let bare: Vec<A> = (0..items.len()).map(|j| at(tr, j, "data", "", false).1).collect();
            for j in 0..items.len() {
                let (bs, u) = (at(tr, j, "data", "", false).0, tr.l.o.univ(l));
                let (params, result) = (bs.len(), pis(tr, &b.fams[j].idx, u));
                let ctors = b.cons.iter().filter(|k| k.fam == j).map(|k| (name(item_at(tr, k.c, ls), "con"), family_con(tr, &b, k, &bare))).collect();
                r.push(Slot { mutual: (items.len() > 1) as u32, ..slot(items[j], name(items[j], "data"), "data", bs, result, Body::Data { params, ctors }) });
            }
        }
        for j in 0..items.len() {
            let (s, (xs, res), it) = (&sigs[j], &opened[j], items[j]);
            let part = if s.res == Res::Pred { "code" } else { "main" };
            let bs = tr.binders(xs, s, &s.takes, false);
            let all = |tr: &mut Tr, p: &str| { let f = tr.l.o.global(&name(it, p), &levels); tr.at_vars(f, &bs) };
            let lev = { let f = tr.cx.mk(Const(d.all[j], ls)); tr.record_sort(f).map_or("0".to_string(), |l| level::alevel(&tr.cx, l)) };
            let (code, form, zero, result) = (all(tr, part), all(tr, "form"), tr.l.o.univ(&lev), tr.ty(*res));
