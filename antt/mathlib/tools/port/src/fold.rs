// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An instance that Mathlib's fast_instance% has unfolded, as the call that was written.
use crate::env::*;
use crate::term::{N::*, *};
use crate::tr::Tr;
use crate::util::*;

#[derive(Default)]
struct M { xs: Vec<E>, got: Map<E, E>, levels: Map<Name, L>, params: Vec<Name> }
impl M {
    fn level(&mut self, cx: &Cx, p: L, l: L) {
        match (cx.ln(p), cx.ln(l)) {
            (LN::Param(u), _) if self.params.contains(&u) => { self.levels.entry(u).or_insert(l); }
            (LN::Succ(a), LN::Succ(b)) => self.level(cx, a, b),
            _ => {}
        }
    }
    /// Binds what it meets; false if types differ.
    fn go(&mut self, cx: &mut Cx, p: E, t: E) -> bool {
        if self.xs.contains(&p) {
            if cx.loose(t) > 0 { return true }
            let had = *self.got.entry(p).or_insert(t);
            return had == t || !matches!(cx.n(cx.local_type(p)), Sort(_)) || cx.quiet(|k| k.defeq(had, t));
        }
        if let (Pi(a, b), Pi(c, d)) | (Lam(a, b), Lam(c, d)) = (cx.n(p), cx.n(t)) { return self.go(cx, a, c) & self.go(cx, b, d) }
        let ((f, xs), (g, ys)) = (cx.spine(p), cx.spine(t));
        let (Const(a, k), Const(b, l)) = (cx.n(f), cx.n(g)) else { return true };
        if a != b || xs.len() != ys.len() { return !matches!((&decl(a).kind, &decl(b).kind), (Kind::Ind(_), Kind::Ind(_))) && cx.level(p) + cx.level(t) > 0 }
        if decl(a).class { for (x, y) in cx.ls(k).into_iter().zip(cx.ls(l)) { self.level(cx, x, y) } }
        let mut ok = true;
        for ((x, y), b) in xs.into_iter().zip(ys).zip(env().binders(decl(a).ty)) { ok &= self.go(cx, x, y) || b.1 == Bi::Inst }
        ok
    }
}
/// λ xs. rfl, if it proves p.
fn by_rfl(t: &mut Tr, p: E) -> Option<E> {
    let top = t.cx.above(&[p]);
    let (xs, r) = t.cx.open_pis(p, top, usize::MAX);
    let (h, s) = t.cx.spine(r);
    let Const(c, ls) = t.cx.n(h) else { return None };
    let (f, at) = if c == t.known.eq { (t.cx.mk(Const(named("Eq.refl"), ls)), 1) } else if c == t.known.iff { (t.cx.call("Iff.refl", &[], &[]), 0) } else { return None };
    if !attempt(|| t.cx.quiet(|k| { k.k.steps = 0; k.defeq(s[at], s[at + 1]) })).unwrap_or(false) { return None }
    let e = t.cx.apps(f, &s[..=at]);
    Some(t.cx.bind(Lam, &xs, e))
}
fn lower(s: &str) -> String { let mut c = s.chars(); c.next().unwrap().to_lowercase().chain(c).collect() }

pub fn instance(t: &mut Tr, own: Name, xs: &[E], b: E, r: E) -> Option<E> {
    let class = t.cx.head_const(r).filter(|&k| decl(k).class)?;
    if !matches!(decl(t.cx.head_const(b)?).kind, Kind::Ctor { .. }) { return None }
    let whole = crate::rec::whole(t, b, 20_000);
    let (mut named, mut pool, mut heads): (Map<&str, Vec<E>>, Vec<E>, Vec<Name>) = (Map::default(), xs.to_vec(), vec![]);
    let (mut todo, mut seen) = (vec![whole], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if seen.len() > 20_000 { return None }
        let (h, ys) = t.cx.spine(e);
        if let Const(g, _) = t.cx.n(h) {
            let s = show(g);
            let maker = ["Function.Injective.", "Function.Surjective.", "Equiv."].iter().find(|p| s.starts_with(**p)).or(s.contains(".induced").then_some(&""));
            let ctor = matches!(decl(g).kind, Kind::Ctor { .. });
            for (x, &y) in env().binders(decl(g).ty).iter().zip(&ys) {
                if t.cx.loose(y) > 0 { continue }
                if x.1 == Bi::Inst || ctor { pool.push(y) } else if maker.is_some() { named.entry(show(x.0)).or_default().push(y) }
            }
            if let Some(p) = maker {
                let c = show(class).rsplit('.').next().unwrap();
                let name = if p.is_empty() { format!("{}.induced", show(class)) } else { format!("{p}{}", lower(c)) };
                if let Some(k) = find(&name).filter(|k| *k != own && !heads.contains(k)) { heads.push(k) }
            }
        } else if !matches!(t.cx.n(h), Local(..)) { t.cx.n(h).map(|x, _| { todo.push(x); x }); }
        todo.extend(ys);
    }
    let why = |w: &str| if logs("fold") { eprintln!("  fold {}: {w}", show(own)) };
    if heads.is_empty() { return None }
    pool.sort(); pool.dedup();
    let mut types: Vec<(E, E)> = vec![];
    for &x in &pool { let u = t.cx.quiet(|k| k.infer(x)); if t.cx.head_const(u).is_some_and(|k| decl(k).class) || matches!(t.cx.n(u), Pi(..)) { types.push((x, u)) } }
    'head: for g in heads {
        let d = decl(g);
        let fresh: Vec<Name> = d.levels.iter().map(|&u| u | 1 << 31).collect();
        let ls: Vec<L> = fresh.iter().map(|&u| t.cx.lmk(LN::Param(u))).collect();
        let ty = t.cx.import(d.ty, &d.levels, &ls);
        let above = t.cx.above(&[b, r]) + xs.len() as u32;
        let (ps, res) = t.cx.open_pis(ty, above, usize::MAX);
        if t.cx.head_const(res) != Some(class) { why("another class"); continue }
        let bs = env().binders(d.ty);
        let mut m = M { xs: ps.clone(), params: fresh.clone(), ..Default::default() };
        m.go(&mut t.cx, res, r);
        for (i, &p) in ps.iter().enumerate() {
            if bs[i].1 == Bi::Inst || m.got.contains_key(&p) { continue }
            let Some(&y) = named.get(show(bs[i].0)).and_then(|v| v.first()) else { continue };
            if matches!(t.cx.n(t.cx.local_type(p)), Sort(_)) { continue }
            let u = t.cx.quiet(|k| k.infer(y));
            m.got.insert(p, y);
            let want = t.cx.local_type(p);
            m.go(&mut t.cx, want, u);
        }
        for (i, &p) in ps.iter().enumerate() {
            if bs[i].1 != Bi::Inst || m.got.contains_key(&p) { continue }
            let want = t.cx.local_type(p);
            let end = |cx: &Cx, mut e: E| { while let Pi(_, b) = cx.n(e) { e = b } cx.head_const(e) };
            let Some(&(y, _)) = types.iter().find(|x| end(&t.cx, x.1) == end(&t.cx, want) && matches!(t.cx.n(x.1), Pi(..)) == matches!(t.cx.n(want), Pi(..))
                && { let had = (m.got.clone(), m.levels.clone()); m.go(&mut t.cx, want, x.1) || { (m.got, m.levels) = had; false } }) else { why(&format!("no instance of {} for {}", end(&t.cx, want).map_or("", show), show(g))); continue 'head };
            m.got.insert(p, y);
        }
        for &p in &ps {
            let (Some(&y), Sort(l)) = (m.got.get(&p), t.cx.n(t.cx.local_type(p))) else { continue };
            let u = t.cx.quiet(|k| { let u = k.infer(y); k.whnf(u) });
            if let Sort(k) = t.cx.n(u) { m.level(&t.cx, l, k) }
        }
        let Some(ls) = fresh.iter().map(|u| m.levels.get(u).copied()).collect::<Option<Vec<L>>>() else { why("levels"); continue };
        // a law that no proof names as such: another that has its type, or rfl
        let (own_ls, mut ys) = (t.cx.levels(&ls), vec![]);
        let mut rest = t.cx.const_type(g, own_ls);
        for (i, p) in ps.iter().enumerate() {
            let Pi(a, r) = t.cx.n(rest) else { unreachable!() };
            let want = t.cx.inst(a, &ys);
            rest = r;
            let law = t.cx.is_prop(want);
            let fits = |t: &mut Tr, y: E| attempt(|| t.cx.quiet(|k| { k.k.steps = 0; let u = k.infer(y); k.defeq(want, u) })).unwrap_or(false);
            let y = m.got.get(p).copied().filter(|&y| !law || fits(t, y)).or_else(|| if !law { None } else { by_rfl(t, want).or_else(|| named.values().flatten().copied().find(|&y| t.cx.is_proof(y) && fits(t, y))) });
            let Some(y) = y else { why(&format!("{} lacks {}", show(g), show(bs[i].0))); continue 'head };
            ys.push(y);
        }
        let e = t.cx.call(show(g), &ls, &ys);
        let fits = attempt(|| {
            let (mark, mut f) = (t.cx.mark(), t.cx.call(show(g), &ls, &[]));
            for &y in &ys {
                let (u, v) = t.cx.quiet(|k| (k.infer(f), k.infer(y)));
                let Pi(a, _) = t.cx.n(u) else { return false };
                if !if t.cx.is_proof(y) { t.cx.quiet(|k| k.defeq(a, v)) } else { t.cx.defeq(a, v) } { why(&format!("an argument's type: {} ≟ {}", t.cx.show(a, 3), t.cx.show(v, 3))); return false }
                f = t.cx.mk(App(f, y))
            }
            let ok = t.cx.defeq(e, b);
            let trace = t.cx.take(mark);
            let mut items = t.items_of(trace);
            items.retain(|&i| !crate::decl::open_by_mark(crate::level::item_const(i).0));
            let line = t.line(&items);
            if !ok || !line.is_empty() { why(&format!("converts: {ok}, line {line:?}")) }
            ok && line.is_empty()
        });
        if let Ok(true) = fits { return Some(e) }
    }
    None
}

/// Does g rest on c, in c's module?
fn reaches(g: Name, c: Name) -> bool {
    let (mut todo, mut seen) = (vec![g], Set::default());
    while let Some(k) = todo.pop() {
        if k == c { return true }
        let d = decl(k);
        if d.module != decl(c).module || !seen.insert(k) { continue }
        todo.extend(env().constants(d.ty));
        if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { todo.extend(env().constants(v)) }
    }
    false
}
/// A value made by constructors, with S.ofDefaults wherever Lean took the defaults.
pub fn defaults(t: &mut Tr, own: Name, b: E) -> Option<E> {
    /// Binds the variables of p to the parts of x; what is no variable and no constructor goes to rest.
    fn go(t: &mut Tr, p: E, x: E, ps: &[E], got: &mut Map<E, E>, rest: &mut Vec<(E, E)>) {
        if ps.contains(&p) { got.entry(p).or_insert(x); return }
        let (f, xs) = t.cx.spine(p);
        let Some(&Kind::Ctor { ind, params, fields, .. }) = t.cx.head_const(f).map(|k| &decl(k).kind).filter(|_| !t.cx.is_proof(p)) else { if !t.cx.is_proof(p) { rest.push((p, x)) } return };
        let (g, ys) = t.cx.spine(x);
        let made = t.cx.head_const(g) == t.cx.head_const(f) && ys.len() == params + fields;
        for i in 0..fields { let y = if made { ys[params + i] } else { t.cx.mk(Proj(ind, i as u32, x)) }; go(t, xs[params + i], y, ps, got, rest) }
    }
    if let Let(_, v, r) = t.cx.n(b) { let r = t.cx.inst(r, &[v]); return defaults(t, own, r) }
    let (h, xs) = t.cx.spine(b);
    let Const(k, ls) = t.cx.n(h) else { return None };
    let Kind::Ctor { ind, params, fields, .. } = decl(k).kind else { return None };
    if xs.len() != params + fields { return None }
    let whole = find(&format!("{}.ofDefaults", show(ind))).filter(|&g| decl(g).module <= decl(own).module && g != own && matches!(decl(g).kind, Kind::Def(..)) && !reaches(g, own)).and_then(|g| {
        let (ty, v, top) = (t.cx.const_type(g, ls), t.cx.const_value(g, ls)?, t.cx.above(&[b]));
        let mut ty = ty;
        for _ in 0..params { let Pi(_, r) = t.cx.n(ty) else { return None }; ty = r }
        let ty = t.cx.inst(ty, &xs[..params]);
        let ps = t.cx.open_pis(ty, top, usize::MAX).0;
        let p = t.cx.beta(v, &[&xs[..params], &ps[..]].concat());
        let (mut got, mut rest) = (Map::default(), vec![]);
        go(t, p, b, &ps, &mut got, &mut rest);
        let ys: Vec<E> = ps.iter().map(|p| got.get(p).copied()).collect::<Option<_>>()?;
        // most of what is given was written
        if ys.iter().filter(|&&y| { let w = crate::rec::whole(t, y, 200); let h = t.cx.head(w); match t.cx.n(h) { Proj(..) => true, Const(c, _) => decl(c).proj.is_some(), _ => false } }).count() > 2 { return None }
        let mark = t.cx.mark();
        let same = attempt(|| rest.iter().all(|&(p, x)| { let p = t.cx.subst(p, &ps, &ys); t.cx.k.steps = 0; t.soft(p, x) }));
        let trace = t.cx.take(mark);
        let mut items = t.items_of(trace);
        items.retain(|&i| !crate::decl::open_by_mark(crate::level::item_const(i).0));
        let f = t.cx.mk(Const(g, ls));
        (matches!(same, Ok(true)) && t.line(&items).is_empty()).then(|| t.cx.apps(f, &[&xs[..params], &ys[..]].concat()))
    });
    if whole.is_some() { return whole }
    let ys: Vec<Option<E>> = xs[params..].iter().map(|&x| defaults(t, own, x)).collect();
    ys.iter().any(|y| y.is_some()).then(|| { let ys: Vec<E> = ys.iter().zip(&xs[params..]).map(|(y, &x)| y.unwrap_or(x)).collect(); t.cx.apps(h, &[&xs[..params], &ys[..]].concat()) })
}

/// An instance on a sealed synonym that is another carried along wrap and unwrap, as S.along.
pub fn along(t: &mut Tr, own: Name, b: E, r: E) -> Option<E> {
    if let Let(_, v, x) = t.cx.n(b) { let x = t.cx.inst(x, &[v]); return along(t, own, x, r) }
    let class = t.cx.head_const(r)?;
    let g = find(&format!("{}.along", show(class))).filter(|&g| decl(g).module <= decl(own).module && g != own && !reaches(g, own))?;
    if !matches!(decl(t.cx.head_const(b)?).kind, Kind::Ctor { .. }) { return None }
    // the casts, and the instances of the class beneath
    let carrier = t.cx.spine(r).1.iter().filter_map(|&x| t.cx.head_const(x)).find(|&k| find(&format!("{}.wrap", show(k))).is_some());
    let (mut casts, mut firsts, mut todo, mut seen): ([Option<E>; 2], Vec<E>, _, _) = ([None; 2], vec![], vec![b], Set::default());
    while let Some(e) = todo.pop() {
