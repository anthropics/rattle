// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A theorem that takes several arguments apart, or one of an indexed type, as clauses: antt solves the indices and drops what cannot be.
use crate::dec_elim::*;
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

#[derive(Clone)]
enum Pat { Var(E), Solved, Con(Name, Ls, Vec<Pat>), /** the record of a boxed type */ Out(Box<Pat>) }
#[derive(Clone)]
struct Case { vars: Vec<E>, pats: Vec<Pat>, /** what stands for each binder */ args: Vec<E>, e: E, p: E, /** equations of indices that are left */ todo: Vec<(E, E)>,
    /// The hypotheses of an induction, each with the indices and the value that it speaks of
    calls: Vec<(E, Vec<E>)>,
    /// Proofs that are members of the predicate's family
    members: Vec<E> }
impl Pat {
    fn put(&mut self, x: E, y: &Pat) { match self { Pat::Var(v) => if *v == x { *self = y.clone() }, Pat::Con(_, _, ps) => for p in ps { p.put(x, y) }, Pat::Out(p) => p.put(x, y), _ => {} } }
}
/// x := v. What hangs on x is bound anew.
fn solve(t: &mut Tr, c: &mut Case, x: E, v: E, pat: Pat) -> Option<()> {
    let (mut from, mut to) = (vec![x], vec![v]);
    c.vars.retain(|&y| y != x);
    let mut hang = vec![];
    loop { let all = [&[x], &hang[..]].concat(); match c.vars.iter().find(|&&y| !hang.contains(&y) && mentions(t, t.cx.local_type(y), &all)) { Some(&y) => hang.push(y), None => break } }
    if mentions(t, v, &hang) { return None }
    hang.sort_by_key(|&y| t.cx.level(y));
    let sorted = |t: &Tr, from: &[E], to: &[E]| { let mut p: Vec<(E, E)> = from.iter().copied().zip(to.iter().copied()).collect(); p.sort_by_key(|p| t.cx.level(p.0)); p.into_iter().unzip::<E, E, Vec<E>, Vec<E>>() };
    for &y in &hang {
        if t.cx.tag(y) == UNBUNDLED { return None }
        let (f, g) = sorted(t, &from, &to);
        let ty = t.cx.subst(t.cx.local_type(y), &f, &g);
        let l = t.cx.above(&[&c.vars[..], &to, &[c.e, c.p]].concat());
        let old = t.v(y, false);
        let n = (l..).map(|l| t.cx.local(l, ty, t.cx.tag(y))).find(|&n| *t.l.vars.entry((n, false)).or_insert(old) == old).unwrap();
        from.push(y); to.push(n);
        c.vars.retain(|&z| z != y);
        c.vars.push(n);
        for p in &mut c.pats { p.put(y, &Pat::Var(n)) }
        for m in &mut c.members { if *m == y { *m = n } }
    }
    for p in &mut c.pats { p.put(x, &pat) }
    let (f, g) = sorted(t, &from, &to);
    (c.e, c.p) = (t.cx.subst(c.e, &f, &g), t.cx.subst(c.p, &f, &g));
    for k in 0..c.args.len() { c.args[k] = t.cx.subst(c.args[k], &f, &g) }
    for k in 0..c.calls.len() { c.calls[k] = (t.cx.subst(c.calls[k].0, &f, &g), c.calls[k].1.iter().map(|&y| t.cx.subst(y, &f, &g)).collect()) }
    for k in 0..c.todo.len() { c.todo[k] = (t.cx.subst(c.todo[k].0, &f, &g), t.cx.subst(c.todo[k].1, &f, &g)) }
    Some(())
}
/// false: two constructors differ.
fn unify(t: &mut Tr, c: &mut Case) -> Option<bool> {
    while let Some((a, b)) = c.todo.pop() {
        if t.cx.is_proof(a) { continue }
        let free = |t: &Tr, x: E, y: E| c.vars.contains(&x) && t.cx.tag(x) == DATA && matches!(t.cx.n(x), Local(..)) && !mentions(t, y, &[x]);
        if free(t, b, a) { solve(t, c, b, a, Pat::Solved)?; continue }
        if free(t, a, b) { solve(t, c, a, b, Pat::Solved)?; continue }
        let ((f, xs), (g, ys)) = (t.cx.spine(a), t.cx.spine(b));
        match (t.cx.head_const(f).map(|k| (k, &decl(k).kind)), t.cx.head_const(g).map(|k| (k, &decl(k).kind))) {
            (Some((k, &Kind::Ctor { params, .. })), Some((l, Kind::Ctor { .. }))) => { if k != l { return Some(false) } c.todo.extend(xs[params..].iter().copied().zip(ys[params..].iter().copied()).rev()) }
            _ => return None, // antt deletes no equation
        }
    }
    Some(true)
}
/// The variable that e takes apart next, after the steps at its head.
fn step(t: &mut Tr, c: &mut Case) -> Option<Cases> {
    for _ in 0..100 {
        c.e = simplify(t, c.e);
        let (h, xs) = t.cx.spine(c.e);
        c.e = match t.cx.n(h) {
            Lam(..) if !xs.is_empty() && (matches!(t.cx.n(xs[0]), Local(..)) || t.cx.is(xs[0], "PProd.mk")) => t.cx.beta(h, &xs),
            Const(k, _) if k == t.known.id && xs.len() >= 2 => t.cx.beta(xs[1], &xs[2..]),
            Const(k, _) if matches!(show(k), "Eq.ndrec" | "Eq.rec") && xs.len() >= 6 && t.soft(xs[1], xs[4]) => t.cx.beta(xs[3], &xs[6..]),
            Const(k, ls) => match rule(k)? {
                R::Inline => inline(t, k, ls, &xs, R::Inline)?,
                R::Brec => induction(t, c.e, k, ls, &xs, c.p, false).or_else(|| induction(t, c.e, k, ls, &xs, c.p, true))?,
                how @ (R::Cases | R::Rec | R::RecOn) => {
                    let mut cs = Cases::of(t, k, ls, how, &xs)?;
                    let (u, ys) = t.cx.spine(cs.major);
                    if let Const(k, l) = t.cx.n(u) { if let Some(b) = crate::kernel::boxed(k).filter(|b| b.unwrap == k && ys.len() == b.n + 1 && c.vars.contains(&ys[b.n])) {
                        let (w, f) = (cs.major_type(t), t.cx.mk(Const(b.wrap, l)));
                        let y = t.fresh(u32::MAX, w, DATA, &[&c.vars[..], &[c.e, c.p]].concat());
                        let v = t.cx.apps(f, &[&ys[..b.n], &[y]].concat());
                        let mut n = c.clone();
                        n.vars.push(y);
                        solve(t, &mut n, ys[b.n], v, Pat::Out(Box::new(Pat::Var(y))))?;
                        *c = n;
                        continue;
                    } }
                    while let Some(&y) = t.cx.head_const(cs.major).filter(|&k| env().casts.contains(&k) && crate::kernel::boxed(k).is_none()).and(t.cx.spine(cs.major).1.last()) { cs.major = y }
                    if let Some(b) = iota(t, &cs) { b } else { return (c.vars.contains(&cs.major) && (t.cx.tag(cs.major) == DATA || c.members.contains(&cs.major) && !cs.inductive())).then_some(cs) }
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}
/// hyp: the shape of the hypotheses, if cs is an induction.
fn split(t: &mut Tr, c: &Case, cs: &Cases, hyp: Option<Sh>) -> Option<Vec<Case>> {
    let x = cs.major;
    let w = cs.major_type(t);
    if !t.soft(t.cx.local_type(x), w) { return None }
    let (h, ps) = t.cx.spine(w);
    let Const(i, ls) = t.cx.n(h) else { return None };
    let d = ind(i)?;
    if d.structure_like() || d.nested > 0 || ps.len() != d.params + d.indices { return None }
    let family = if c.members.contains(&x) { let u = t.use_sig(i, ls).0; Some(crate::ind::family_tags(t, u.item)?) } else { None };
    let mut r = vec![];
    for (j, &k) in d.ctors.iter().enumerate() {
        let s = t.use_sig(k, ls).1;
        let mut ty = t.cx.const_type(k, ls);
        for _ in 0..d.params { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
        let (mut end, mut fs, mut es, mut m) = (t.cx.inst(ty, &ps[..d.params]), vec![], [&c.vars[..], &[c.e, c.p]].concat(), cs.minors[j]);
        while let Pi(a, b) = t.cx.n(end) {
            let tag = if let Some(f) = &family { f[j][fs.len()].unwrap_or(proof_tag(EL)) } else if let PK::Proof(h) = s.params[d.params + fs.len()].kind { proof_tag(h) } else { DATA };
            let y = field(t, &mut m, end, a, tag, &mut es);
            fs.push(y);
            end = t.cx.inst(b, &[y]);
        }
        let mut n = c.clone();
        n.vars.extend(&fs);
        if let Some(f) = &family { n.members.extend(fs.iter().zip(&f[j]).filter(|x| x.1.is_none()).map(|x| *x.0)) }
        if let Some(h) = hyp {
            let mut ys = fs.clone();
            for &f in &fs {
                let (g, zs) = t.cx.spine(t.cx.local_type(f));
                if t.cx.head_const(g) != Some(i) { continue }
                let at = [&zs[d.params..], &[f]].concat();
                let q = t.cx.beta(cs.motive, &at);
                if !t.has_shape(h, q) { return None }
                let y = field(t, &mut m, u32::MAX, q, proof_tag(h), &mut es);
                ys.push(y); n.vars.push(y); n.calls.push((y, at));
            }
            n.e = t.cx.beta(cs.minors[j], &[&ys[..], &cs.extra].concat());
        }
        let f = t.cx.mk(Const(k, ls));
        let made = t.cx.apps(f, &[&ps[..d.params], &fs[..]].concat());
        // x goes first, and the indices follow it through the substitutions
        n.todo = ps[d.params..].iter().copied().zip(t.cx.spine(end).1[d.params..].iter().copied()).rev().collect();
        solve(t, &mut n, x, made, Pat::Con(k, ls, fs.iter().map(|&f| Pat::Var(f)).collect()))?;
        if unify(t, &mut n)? { r.push(n) }
