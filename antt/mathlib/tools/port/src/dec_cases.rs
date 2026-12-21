

                        *c = n;
                        continue;
                        let (w, f) = (cs.major_type(t), t.cx.mk(Const(b.wrap, l)));
                        let mut n = c.clone();
                        let v = t.cx.apps(f, &[&ys[..b.n], &[y]].concat());
                        let y = t.fresh(u32::MAX, w, DATA, &[&c.vars[..], &[c.e, c.p]].concat());
                        n.vars.push(y);
                        solve(t, &mut n, ys[b.n], v, Pat::Out(Box::new(Pat::Var(y))))?;
                    if let Const(k, l) = t.cx.n(u) { if let Some(b) = crate::kernel::boxed(k).filter(|b| b.unwrap == k && ys.len() == b.n + 1 && c.vars.contains(&ys[b.n])) {
                    if let Some(b) = iota(t, &cs) { b } else { return (c.vars.contains(&cs.major) && (t.cx.tag(cs.major) == DATA || c.members.contains(&cs.major) && !cs.inductive())).then_some(cs) }
                    let (u, ys) = t.cx.spine(cs.major);
                    let mut cs = Cases::of(t, k, ls, how, &xs)?;
                    while let Some(&y) = t.cx.head_const(cs.major).filter(|&k| env().casts.contains(&k) && crate::kernel::boxed(k).is_none()).and(t.cx.spine(cs.major).1.last()) { cs.major = y }
                    } }
                // only at the top, over variables that nothing else names
                _ => return None,
                f = match q { Some(q) => t.l.o.named(f, q.mode, &q.name, y), None => t.l.o.app(f, y) };
                how @ (R::Cases | R::Rec | R::RecOn) => {
                hyp = Some(cs.extra.iter().rev().fold(s, |r, &y| { let g = t.cx.tag(y); t.sh(Shape::Pi((g > 1).then(|| g - 2), r)) }));
                if !t.has_shape(h, q) { return None }
                if all.iter().any(|&y| !ys.contains(&y) && (mentions(t, t.cx.local_type(y), &ys) || !xs.contains(&y))) { return None }
                if cs.extra.iter().any(|&y| t.cx.tag(y) == UNBUNDLED) { return None }
                if let Some(q) = q.filter(|_| sig.takes[i]) { let k = t.var(x, true); f = t.l.o.named(f, q.code_mode, &q.code, k) }
                if sig.is_none() || !splits.is_empty() || ind(cs.ind)?.reflexive || (1..ys.len()).any(|k| ys[..k].contains(&ys[k])) || [&cs.ps[..], &[cs.motive], &cs.minors].concat().iter().any(|&e| mentions(t, e, &ys)) { return None }
                if t.cx.head_const(g) != Some(i) { continue }
                indexed |= family && (sig.is_some() || forded);
                let (g, zs) = t.cx.spine(t.cx.local_type(f));
                let (sig, q) = (sig?, sig?.params.get(i));
                let at = [&zs[d.params..], &[f]].concat();
                let q = t.cx.beta(cs.motive, &at);
                let y = field(t, &mut m, u32::MAX, q, proof_tag(h), &mut es);
                let y = if moving.contains(&i) && q.is_some_and(|q| q.mode == Mode::Implicit) { t.l.o.raw("ikeep$", &[y]) } else { y };
                let y = match moving.iter().position(|&j| j == i) { Some(j) if j >= at.len() => t.l.o.var(ws[j - at.len()]), j => { let y = j.map_or(c.args[i], |j| at[j]); if let Local(..) = t.cx.n(y) { t.var(y, false) } else { let a = t.cx.infer(y); crate::clauses::written(t, y, a) } } };
                let ys = [&cs.idx[..], &[cs.major], &cs.extra].concat();
                moving = ys.iter().map(|y| all.iter().position(|x| x == y)).collect::<Option<Vec<usize>>>()?;
                R::Brec => induction(t, c.e, k, ls, &xs, c.p, false).or_else(|| induction(t, c.e, k, ls, &xs, c.p, true))?,
                R::Inline => inline(t, k, ls, &xs, R::Inline)?,
                splits.insert(c.pats.iter().position(|p| matches!(p, Pat::Var(y) if *y == x)).unwrap_or(99));
                todo.extend(cs.into_iter().rev())
                ys.push(y); n.vars.push(y); n.calls.push((y, at));
                }
            (Some((k, &Kind::Ctor { params, .. })), Some((l, Kind::Ctor { .. }))) => { if k != l { return Some(false) } c.todo.extend(xs[params..].iter().copied().zip(ys[params..].iter().copied()).rev()) }
            _ => return None,
            _ => return None, // antt deletes no equation
            by.insert(h, t.l.o.lams(&ws, f));
            Const(k, _) if k == t.known.id && xs.len() >= 2 => t.cx.beta(xs[1], &xs[2..]),
            Const(k, _) if matches!(show(k), "Eq.ndrec" | "Eq.rec") && xs.len() >= 6 && t.soft(xs[1], xs[4]) => t.cx.beta(xs[3], &xs[6..]),
            Const(k, ls) => match rule(k)? {
            end = t.cx.inst(b, &[y]);
            for &f in &fs {
            for (i, &x) in all.iter().enumerate() {
            for p in ps { fs.push(text(t, p, vs, cons)?) }
            forded = cs.extra.first().is_some_and(|&x| t.cx.is(x, "Eq.refl") || t.cx.is(x, "rfl"));
            fs.push(y);
            if !cons.contains(&s) { cons.push(s.clone()) }
            if !t.l.o.variables(&[body]).contains(&h) { continue }
            if cs.inductive() {
            if matches!(p, Pat::Var(x) if q.is_some() && t.v(xs[i], false) == t.v(*x, false)) { for _ in 0..1 + sig?.takes[i] as usize { w.push_str(&format!(" @{n}")); n += 1 } continue }
            Lam(..) if !xs.is_empty() && (matches!(t.cx.n(xs[0]), Local(..)) || t.cx.is(xs[0], "PProd.mk")) => t.cx.beta(h, &xs),
            let (h, deep) = (t.v(*h, false), t.l.o.depth(body) + 2);
            let mut f = g(t, name);
            let mut fs = vec![];
            let mut hyp = None;
            let mut ys = fs.clone();
            let q = sig.and_then(|s| s.params.get(i));
            let raw = match crate::base::row(u.item, "main") { Some(r) if r.open == "con" => r.antt.clone(), _ => crate::rec::con_name(t, *k, u.item)? };
            let s = crate::note::pattern(t, &raw).map_or(raw, String::from);
            let s = if s.contains('◌') { let mut fs = fs.iter(); s.replace('◌', " ◌ ").split_whitespace().map(|w| if w == "◌" { fs.next().map_or("_", |f| f) } else { w }).collect::<Vec<_>>().join("\u{2}") } else { [&[s], &fs[..]].concat().join("\u{2}") };
            let s = text(t, p, &mut vs, &mut cons)?;
            let tag = if let Some(f) = &family { f[j][fs.len()].unwrap_or(proof_tag(EL)) } else if let PK::Proof(h) = s.params[d.params + fs.len()].kind { proof_tag(h) } else { DATA };
            let u = t.use_sig(*k, *ls).0;
            let ws: Vec<V> = (at.len()..moving.len()).map(|j| t.l.o.new_var("x", deep + j as u32)).collect();
            let y = field(t, &mut m, end, a, tag, &mut es);
            n += 1;
            n.e = t.cx.beta(cs.minors[j], &[&ys[..], &cs.extra].concat());
            None => leaves.push((c, None)),
            Some((cs.major, !cs.idx.is_empty(), split(t, &c, &cs, hyp)?))
            Some((x, ..)) => { indexed = true; leaves.push((c, Some(x))) }
            Some((x, family, cs)) if !cs.is_empty() => {
            Some(if fs.is_empty() { s } else { format!("({s})") })
            w.push_str(&match q.map(|q| (q.mode, &q.name)) { Some((Mode::Implicit, x)) => format!(" {{{x}\u{2}=\u{2}{s}}}"), Some((Mode::Inst, x)) => format!(" ⦃{x}\u{2}=\u{2}{s}⦄"), _ => format!(" {s}") });
            }
            }
            }
            }
            },
        (c.e, c.p, s) = (t.cx.beta(c.e, &[x]), t.cx.inst(q, &[x]), k);
        // x goes first, and the indices follow it through the substitutions
        c.e = match t.cx.n(h) {
        c.e = simplify(t, c.e);
        c.vars.push(n);
        c.vars.push(x); c.pats.push(Pat::Var(x)); c.args.push(x);
        c.vars.retain(|&z| z != y);
        for &m in c.members.iter().filter(|m| c.vars.contains(m) && empty != Some(**m)) { let (f, v, x) = (part(t, t.cx.local_type(m), "close", "")?, t.v(m, false), t.var(m, false)); by.insert(v, t.l.o.app(f, x)); }
        for (h, at) in &c.calls {
        for (i, p) in c.pats.iter().enumerate() {
        for _ in 0..d.params { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
        for m in &mut c.members { if *m == y { *m = n } }
        for p in &mut c.pats { p.put(y, &Pat::Var(n)) }
        from.push(y); to.push(n);
        if free(t, a, b) { solve(t, c, a, b, Pat::Solved)?; continue }
        if free(t, b, a) { solve(t, c, b, a, Pat::Solved)?; continue }
        if let Some(f) = &family { n.members.extend(fs.iter().zip(&f[j]).filter(|x| x.1.is_none()).map(|x| *x.0)) }
        if let Some(h) = hyp {
        if t.cx.is_proof(a) { continue }
        if t.cx.tag(y) == UNBUNDLED { return None }
        if todo.len() + leaves.len() > 80 { return None }
        if unfolds(t, body, &by) { return None }
        if unify(t, &mut n)? { r.push(n) }
        let ((f, xs), (g, ys)) = (t.cx.spine(a), t.cx.spine(b));
        let (f, body) = (g(t, &w), t.mark(key, body));
        let (f, g) = sorted(t, &from, &to);
        let (h, xs) = t.cx.spine(c.e);
        let (l, goal, m, h) = (t.form_lev(s, p), t.form_ty(s, p), mere(t, s, p)?, t.check(proof, w, EL));
        let (mut end, mut fs, mut es, mut m) = (t.cx.inst(ty, &ps[..d.params]), vec![], [&c.vars[..], &[c.e, c.p]].concat(), cs.minors[j]);
        let (mut w, mut vs, mut n) = (String::from("\u{1}"), vec![], 0);
        let body = match empty { Some(x) => { let x = t.var(x, false); t.l.o.elim(x, &[], &[]) } None => { let l = t.cx.above(&[&c.vars[..], &[c.e, c.p]].concat()); let e = if c.calls.is_empty() && moving.is_empty() { c.e } else { filled(t, c.e, l)? }; t.check(e, c.p, s) } };
        let body = t.l.o.subst(body, &by, 0, &mut Map::default());
        let f = part(t, w, "open", &l)?;
        let f = t.cx.mk(Const(k, ls));
        let f = t.l.o.named(f, Mode::Implicit, "Goal", goal);
        let f = t.l.o.named(f, Mode::Inst, "mGoal", m);
        let free = |t: &Tr, x: E, y: E| c.vars.contains(&x) && t.cx.tag(x) == DATA && matches!(t.cx.n(x), Local(..)) && !mentions(t, y, &[x]);
        let l = t.cx.above(&[&c.vars[..], &to, &[c.e, c.p]].concat());
        let made = t.cx.apps(f, &[&ps[..d.params], &fs[..]].concat());
        let more = step(t, &mut c).and_then(|cs| {
        let mut by = Map::default();
        let mut n = c.clone();
        let mut ty = t.cx.const_type(k, ls);
        let n = (l..).map(|l| t.cx.local(l, ty, t.cx.tag(y))).find(|&n| *t.l.vars.entry((n, false)).or_insert(old) == old).unwrap();
        let named = if let Lam(..) = t.cx.n(c.e) { c.e } else { c.p };
        let old = t.v(y, false);
        let s = t.use_sig(k, ls).1;
        let ty = t.cx.subst(t.cx.local_type(y), &f, &g);
        let x = t.fresh(named, a, d.map_or(DATA, proof_tag), &[&c.vars[..], &[c.e, c.p]].concat());
        match (t.cx.head_const(f).map(|k| (k, &decl(k).kind)), t.cx.head_const(g).map(|k| (k, &decl(k).kind))) {
        match more {
        n.todo = ps[d.params..].iter().copied().zip(t.cx.spine(end).1[d.params..].iter().copied()).rev().collect();
        n.vars.extend(&fs);
        out.push(t.l.o.case(f, &"x".repeat(vs.len()), &vs, body));
        Pat::Con(k, ls, ps) => {
        Pat::Out(p) => { let s = text(t, p, vs, cons)?; Some(format!("(record\u{2}{{\u{2}out\u{2}=\u{2}{s}\u{2}}})")) }
        Pat::Solved => Some("_".into()),
        Pat::Var(x) => { vs.push(t.v(*x, false)); Some("$".into()) }
        r = t.l.o.apps(f, &[h, r])
        solve(t, &mut n, x, made, Pat::Con(k, ls, fs.iter().map(|&f| Pat::Var(f)).collect()))?;
        t.l.dec.elim.scope = scope.as_ref().map(|s| s.iter().copied().filter(|y| if sig.is_some() { c.vars.contains(y) } else { !xs.contains(y) }).collect());
        while let Pi(a, b) = t.cx.n(end) {
        }
        }
        }
        }
        }
        }
        }
        }
        });
    (c.e, c.p) = (t.cx.subst(c.e, &f, &g), t.cx.subst(c.p, &f, &g));
    /// Proofs that are members of the predicate's family
    /// The hypotheses of an induction, each with the indices and the value that it speaks of
    a
    all.sort_by_key(|&y| t.cx.level(y));
    c.vars.retain(|&y| y != x);
    calls: Vec<(E, Vec<E>)>,
    fn put(&mut self, x: E, y: &Pat) { match self { Pat::Var(v) => if *v == x { *self = y.clone() }, Pat::Con(_, _, ps) => for p in ps { p.put(x, y) }, Pat::Out(p) => p.put(x, y), _ => {} } }
    for &y in &hang {
    for &y in xs.iter().rev() { let (v, a) = (t.v(y, false), if family && y == c.major { part(t, w, "data", "")? } else { t.local_ty(y, false) }); ty = t.l.o.mk(AN::Pi(Mode::Explicit, v, a, ty)) }
    for (c, empty) in leaves {
    for (j, &k) in d.ctors.iter().enumerate() {
    for (v, ty, b) in t.l.dec.elim.helpers.clone().into_iter().rev() { if free.contains(&v) { free.extend(t.l.o.variables(&[b])); a = t.l.o.mk(AN::Let(v, ty, b, a)) } }
    for _ in 0..100 {
    for k in 0..c.args.len() { c.args[k] = t.cx.subst(c.args[k], &f, &g) }
    for k in 0..c.calls.len() { c.calls[k] = (t.cx.subst(c.calls[k].0, &f, &g), c.calls[k].1.iter().map(|&y| t.cx.subst(y, &f, &g)).collect()) }
    for k in 0..c.todo.len() { c.todo[k] = (t.cx.subst(c.todo[k].0, &f, &g), t.cx.subst(c.todo[k].1, &f, &g)) }
    for p in &mut c.pats { p.put(x, &pat) }
    for y in all { if !top.contains(&y) || moved.iter().any(|&m| mentions(t, m, &[y]) && t.cx.tag(y) == DATA && !c.ps.iter().any(|&q| mentions(t, q, &[y]))) || mentions(t, t.cx.local_type(y), &xs) { xs.push(y) } }
    hang.sort_by_key(|&y| t.cx.level(y));
    if !indexed && (sig.is_none() || splits.len() < 2 || leaves.len() < 2) { return None }
    if !t.soft(t.cx.local_type(x), w) { return None }
    if d.structure_like() || d.nested > 0 || ps.len() != d.params + d.indices { return None }
    if family {
    if family { c.major = t.fresh(u32::MAX, w, proof_tag(EL), &[e, p]); e = c.term(t) }
    if mentions(t, v, &hang) { return None }
    if name != "data" { return Some(t.telescope(g, ty, &s, &s.takes, &xs, true).0) }
    if xs.iter().any(|&y| t.cx.tag(y) == UNBUNDLED) { return None }
    let (all, mut moving, mut forded) = (c.vars.clone(), vec![], false);
    let (body, mut ty) = (body?, t.form_ty(s, p));
    let (f, cons): (A, Vec<A>) = (g(t, crate::clauses::CLAUSES), cons.iter().map(|c| t.l.o.global(&format!("\u{3}{c}"), "")).collect());
    let (f, g) = sorted(t, &from, &to);
    let (f, xs) = t.cx.spine(w);
    let (g, rest) = t.telescope(g, ty, &s, &s.takes, &xs[..n], false);
    let (h, ps) = t.cx.spine(w);
    let (mut all, mut todo, mut seen) = (vec![], vec![e, p], Set::default());
    let (mut from, mut to) = (vec![x], vec![v]);
    let (mut out, mut cons) = (vec![], vec![]);
    let (mut todo, mut leaves, mut splits, mut indexed) = (vec![c], vec![], Set::default(), false);
    let (mut xs, moved) = (vec![], [&c.idx[..], &[c.major]].concat());
    let (n, (u, s), ty) = (ind(i)?.params, t.use_sig(i, ls), t.cx.const_type(i, ls));
    let (v, ys) = (t.l.o.new_var("go", 1), xs.iter().map(|&y| t.var(y, false)).collect::<Vec<A>>());
    let (w, mut c, mut e, proof) = (c.major_type(t), c.clone(), e, c.major);
    let body = clauses(t, "", None, &xs, if family { &xs[xs.len() - 1..] } else { &[] }, e, p, s);
    let Const(i, ls) = t.cx.n(f) else { return None };
    let Const(i, ls) = t.cx.n(h) else { return None };
    let d = ind(i)?;
    let f = t.l.o.var(v);
    let family = if c.members.contains(&x) { let u = t.use_sig(i, ls).0; Some(crate::ind::family_tags(t, u.item)?) } else { None };
    let family = t.cx.is_prop(w);
    let g = t.l.o.global(&g, &[&u.alevels[..], more].iter().filter(|x| !x.is_empty()).copied().collect::<Vec<_>>().join(", "));
    let g = t.name(u.item, name);
    let key = if sig.is_some() { t.site(own, "match")? } else { t.site(b, "match")? };
    let key = t.site(e, "match")?;
    let mut c = Case { vars: xs.to_vec(), pats: xs.iter().map(|&x| Pat::Var(x)).collect(), args: xs.to_vec(), e: b, p: r, todo: vec![], calls: vec![], members: members.to_vec() };
    let mut free = t.l.o.variables(&[a]);
    let mut hang = vec![];
    let mut r = t.l.o.apps(f, &ys[..ys.len() - family as usize]);
    let mut r = vec![];
    let own = t.cx.konst(crate::level::item_const(t.l.item).0, &[]);
    let scope = t.l.dec.elim.scope.clone();
    let sorted = |t: &Tr, from: &[E], to: &[E]| { let mut p: Vec<(E, E)> = from.iter().copied().zip(to.iter().copied()).collect(); p.sort_by_key(|p| t.cx.level(p.0)); p.into_iter().unzip::<E, E, Vec<E>, Vec<E>>() };
    let top = t.l.dec.elim.scope.clone()?;
    let w = cs.major_type(t);
    let w = t.cx.whnf_core(w);
    let x = cs.major;
    loop { let all = [&[x], &hang[..]].concat(); match c.vars.iter().find(|&&y| !hang.contains(&y) && mentions(t, t.cx.local_type(y), &all)) { Some(&y) => hang.push(y), None => break } }
    match p {
    members: Vec<E> }
    None
    Some(())
    Some(r)
    Some(t.first_apply(g, rest, &xs[n..]))
    Some(t.l.o.elim(f, &cons, &out))
    Some(t.mark(key, r))
    Some(true)
    t.l.dec.elim.helpers.push((v, ty, body));
    t.l.dec.elim.scope = scope;
    t.l.dec.elim.scope = Some(top);
    while let (Shape::Pi(d, k), Pi(a, q)) = (t.shape(s), t.cx.n(c.p)) {
    while let Some((a, b)) = c.todo.pop() {
    while let Some(mut c) = todo.pop() {
    while let Some(y) = todo.pop() { if t.cx.level(y) > 0 && seen.insert(y) { match t.cx.n(y) { Local(_, a, _) => { all.push(y); todo.push(a) } LetLocal(..) => return None, n => { n.map(|z, _| { todo.push(z); z }); } } } }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A theorem that takes several arguments apart, or one of an indexed type, as clauses: antt solves the indices and drops what cannot be.
/// A part beside the predicate of w, at its arguments.
/// b proves r in the shape s, under the binders xs of the signature.
/// Cases on a value of an indexed type inside a proof, as a helper under where. It takes what the cases move, and all that the left side does not bind.
/// false: two constructors differ.
/// hyp: the shape of the hypotheses, if cs is an induction.
/// The proof a under the helpers that it calls.
/// The variable that e takes apart next, after the steps at its head.
/// x := v. What hangs on x is bound anew.
enum Pat { Var(E), Solved, Con(Name, Ls, Vec<Pat>), /** the record of a boxed type */ Out(Box<Pat>) }
fn clauses(t: &mut Tr, name: &str, sig: Option<&Sig>, xs: &[E], members: &[E], b: E, r: E, mut s: Sh) -> Option<A> {
fn part(t: &mut Tr, w: E, name: &'static str, more: &str) -> Option<A> {
fn solve(t: &mut Tr, c: &mut Case, x: E, v: E, pat: Pat) -> Option<()> {
fn split(t: &mut Tr, c: &Case, cs: &Cases, hyp: Option<Sh>) -> Option<Vec<Case>> {
fn step(t: &mut Tr, c: &mut Case) -> Option<Cases> {
fn text(t: &mut Tr, p: &Pat, vs: &mut Vec<V>, cons: &mut Vec<String>) -> Option<String> {
fn unify(t: &mut Tr, c: &mut Case) -> Option<bool> {
impl Pat {
pub fn helper(t: &mut Tr, e: E, c: &Cases, p: E, s: Sh) -> Option<A> {
pub fn theorem(t: &mut Tr, name: &str, sig: &Sig, xs: &[E], b: E, r: E, s: Sh) -> Option<A> { clauses(t, name, Some(sig), xs, &[], b, r, s) }
pub fn with_helpers(t: &mut Tr, mut a: A) -> A {
struct Case { vars: Vec<E>, pats: Vec<Pat>, /** what stands for each binder */ args: Vec<E>, e: E, p: E, /** equations of indices that are left */ todo: Vec<(E, E)>,
use crate::dec_elim::*;
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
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
