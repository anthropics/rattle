// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition by structural recursion as clauses, in place of brecOn; and its eq_def by the same cases.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::rec::ALT;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{LazyLock, RwLock};

/// The mark of a body that is clauses: an elim of this name, with the constructors for motives and a template for each case's head.
/// In a template @i is the binder i as it stands, and $ a variable of the pattern.
pub const CLAUSES: &str = "\u{1}clauses";
/// The local that stands for the function at its fixed parameters, and what each binder of a call is given.
#[derive(Clone)]
pub struct Me { pub x: E, head: A, args: Vec<(Mode, String, Result<A, usize>)>, n: usize, kinds: Vec<PK>, at: Option<A>, /** the indices come first */ k: usize }
static DONE: LazyLock<RwLock<Set<ItemId>>> = LazyLock::new(Default::default);
pub fn done(i: ItemId) -> bool { DONE.read().unwrap().contains(&i) }
pub fn mark(i: ItemId) { DONE.write().unwrap().insert(i); }
/// These keep Lean's form.
pub fn off(c: Name) -> bool {
    static NOT: LazyLock<Set<String>> = LazyLock::new(|| include_str!("../base/NOCLAUSE.txt").lines().map(String::from).collect());
    NOT.contains(show(c)) || NOT.contains("*")
}

/// The argument that gets smaller, with the constructors of the patterns.
pub fn written(tr: &mut Tr, x: E, a: E) -> A {
    let (h, xs) = tr.cx.spine(x);
    let Const(k, ls) = tr.cx.n(h) else { return tr.first_arg(x, a) };
    let Kind::Ctor { params, ind, .. } = decl(k).kind else { return tr.first_arg(x, a) };
    if crate::table::held() && matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like()) { return tr.first_arg(x, a) }
    let u = tr.use_sig(k, ls).0;
    let was = std::mem::take(&mut tr.l.rec.on);
    let n = crate::rec::con_name(tr, k, u.item);
    tr.l.rec.on = was;
    let Some(n) = n else { crate::fail!("clauses", "a constructor") };
    let mut f = tr.l.o.global(&n, "");
    for &y in &xs[params..] { let y = if let Local(..) = tr.cx.n(y) { tr.var(y, false) } else { let t = tr.cx.infer(y); written(tr, y, t) }; f = tr.l.o.app(f, y) }
    f
}
/// The proof a of p with variables for its recursive calls, so that it can be a lemma; then at the calls.
pub fn over_calls(tr: &mut Tr, a: E, p: E, s: Sh) -> Option<A> {
    let me = tr.l.rec.me.clone()?;
    fn go(cx: &mut Cx, e: E, me: &Me, top: u32, found: &mut Vec<(E, E)>, seen: &mut Map<E, E>) -> E {
        if cx.level(e) < cx.level(me.x) { return e }
        if let Some(&r) = seen.get(&e) { return r }
        let (h, xs) = cx.spine(e);
        let r = if h == me.x && xs.len() == me.n && cx.loose(e) == 0 {
            let t = cx.infer(e);
            let t = cx.head_beta(t);
            let x = cx.local(top + found.len() as u32, t, DATA);
            found.push((e, x));
            x
        } else { let m = cx.n(e).map(|x, _| go(cx, x, me, top, found, seen)); cx.remk(e, m) };
        seen.insert(e, r);
        r
    }
    let (top, mut found, mut seen) = (tr.cx.above(&[a, p]), vec![], Map::default());
    let (a, p) = (go(&mut tr.cx, a, &me, top, &mut found, &mut seen), go(&mut tr.cx, p, &me, top, &mut found, &mut seen));
    if found.is_empty() { return None }
    let h = tr.proof_arg(a, p, s);
    let by: Map<V, A> = found.iter().map(|&(e, x)| (tr.v(x, false), tr.val(e))).collect();
    Some(crate::ind::subst(&mut tr.l.o, h, &by))
}
/// Added to the place of a type, for its code.
const CODE: usize = 1000;
/// A recursive call.
pub fn call(tr: &mut Tr, xs: &[E], want: Want) -> A {
    let me = tr.l.rec.me.clone().unwrap();
    if xs.len() < me.n { crate::fail!("clauses", "a call lacks arguments") }
    let (mut t, mut ys, mut codes) = (tr.cx.local_type(me.x), vec![], Map::default());
    for &x in &xs[..me.n] { let Pi(a, b) = tr.cx.n(t) else { crate::fail!("clauses", "the type of a call") }; let y = if ys.len() == me.k { written(tr, x, a) } else if let PK::Type { arity, .. } = me.kinds[ys.len()] {
        if me.args.iter().any(|y| y.2 == Err(ys.len() + CODE)) { codes.insert(ys.len() + CODE, tr.family_arg(x, a, arity, Want::Code)); }
        tr.family_arg(x, a, arity, Want::Ty)
    } else if let PK::Proof(s) = me.kinds[ys.len()] { tr.proof_arg(x, a, s) } else { tr.first_arg(x, a) }; ys.push(y); t = tr.cx.inst(b, &[x]); t = tr.cx.head_beta(t) }
    // antt reads the argument of recursion off the text, so it stays written
    if me.args.iter().any(|y| y.0 == Mode::Implicit && y.2 == Err(me.k)) { ys[me.k] = tr.l.o.raw("ikeep$", &[ys[me.k]]) }
    let f = me.args.iter().fold(me.head, |f, (m, n, x)| tr.l.o.named(f, *m, n, x.unwrap_or_else(|k| if k >= CODE { codes[&k] } else { ys[k] })));
    let f = me.at.map_or(f, |i| tr.l.o.app(f, i));
    let r = tr.first_apply(f, t, &xs[me.n..]);
    tr.unbundle(r, want)
}

/// A term that Lean's unfolding has left of a function that is given by clauses, as a call of it.
pub fn fold(tr: &mut Tr, e: E) -> Option<E> { fold_at(tr, e).map(|r| r.0) }
/// With the place of the argument that gets smaller.
pub fn fold_at(tr: &mut Tr, e: E) -> Option<(E, usize)> {
    let (h, xs) = tr.cx.spine(e);
    let indices = |t: &str| match &decl(find(t)?).kind { Kind::Ind(i) => Some((i.params, i.indices)), _ => None };
    let peel = |cx: &Cx, mut f: E| { while let Lam(_, b) = cx.n(f) { f = b } let (h, mut xs) = cx.spine(f); xs.truncate(xs.iter().position(|&x| cx.loose(x) > 0).unwrap_or(xs.len())); (h, xs) };
    // the step, the indices with the value, and the other arguments; or the step at all of these
    let (f, at): (E, Option<(Vec<E>, &[E])>) = match tr.cx.n(h) {
        Const(c, _) if decl(c).aux_rec && show(c).ends_with(".brecOn") => {
            if show(level::item_mask(tr.l.item).0).ends_with(".nat_eq") { return None }
            let (p, k) = indices(show(c).strip_suffix(".brecOn")?)?;
            (*xs.get(p + k + 2)?, Some((xs[p + 1..p + k + 2].to_vec(), &xs[p + k + 3..])))
        }
        Const(c, _) if show(c).ends_with("._f") => (e, None),
        n => {
            let (x, rest) = match n { Proj(s, 0, x) if show(s) == "PProd" => (x, &xs[..]), Const(c, _) if show(c) == "PProd.fst" && xs.len() >= 3 => (xs[2], &xs[3..]), _ => return None };
            fn part(cx: &Cx, x: E) -> E {
                let Proj(s, i, y) = cx.n(x) else { return x };
                let y = part(cx, y);
                if show(s) == "PProd" && cx.is(y, "PProd.mk") { cx.spine(y).1.get(2 + i as usize).map_or(x, |&z| part(cx, z)) } else { x }
            }
            let (r, ys) = tr.cx.spine(part(&tr.cx, x));
            let Const(r, _) = tr.cx.n(r) else { return None };
            if show(r) == "PProd.mk" && ys.len() == 4 { let e = tr.cx.beta(ys[2], rest); return fold_at(tr, e) }
            match &decl(r).kind {
                Kind::Rec(d) if ys.len() == d.major() + 1 && d.minors > 0 => {
                    let mut f = ys[d.major() - d.indices - 1];
                    while let Lam(_, b) = tr.cx.n(f) { f = b }
                    (*tr.cx.spine(f).1.get(2)?, Some((ys[d.major() - d.indices..].to_vec(), rest)))
                }
                _ => { let (p, k) = indices(show(r).strip_suffix(".brecOn.go")?)?; if ys.len() != p + k + 3 { return None } (ys[p + k + 2], Some((ys[p + 1..p + k + 2].to_vec(), rest))) }
            }
        }
    };
    let (f, given) = peel(&tr.cx, f);
    let Const(f, ls) = tr.cx.n(f) else { return None };
    let c = find(show(f).strip_suffix("._f")?)?;
    if decl(c).levels != decl(f).levels || level::item_mask(tr.l.item).0 == c || !matches!(decl(c).kind, Kind::Def(..)) { return None }
    let u = tr.use_sig(c, ls).0;
    if !DONE.read().unwrap().contains(&u.item) && crate::base::twin(u.item).is_none() { return None }
    let t = tr.cx.const_type(c, ls);
    let (ps, _) = tr.cx.open_pis(t, 1 << 20, env().binders(decl(c).ty).len());
    let v = tr.cx.const_value(c, ls)?;
    let (mut v, mut ps) = (tr.cx.beta(v, &ps), ps);
    while let Lam(d, b) = tr.cx.n(v) { let y = tr.cx.local((1 << 20) + ps.len() as u32, d, 0); ps.push(y); v = tr.cx.inst(b, &[y]) }
    let (b, a) = tr.cx.spine(v);
    let k = indices(show(tr.cx.head_const(b)?).strip_suffix(".brecOn")?)?.1;
    let step = a.iter().position(|&y| matches!(tr.cx.n(peel(&tr.cx, y).0), Const(g, _) if g == f))?;
    let fixed = peel(&tr.cx, a[step]).1;
    let n = fixed.len();
    let (major, rest) = match at {
        Some(x) => x,
        None => {
            let below = *xs.get(n + k + 1)?;
            let mut x = below;
            while let Some(y) = tr.cx.spine(x).1.get(2).copied().filter(|_| tr.cx.is(x, "PProd.mk")) { x = y }
            if !tr.cx.is_ctor_app(xs[n + k]) || !tr.cx.head_const(x).is_some_and(|r| matches!(decl(r).kind, Kind::Rec(_)) || show(r).ends_with(".brecOn.go")) { return None }
            (xs[n..=n + k].to_vec(), &xs[n + k + 2..])
        }
    };
    if given.len() < n || rest.len() < a.len() - step - 1 { return None }
    let from = [&fixed[..], &a[step - 1 - k..step], &a[step + 1..]].concat();
    let to = [&given[..n], &major[..], rest].concat();
    let args: Vec<E> = ps.iter().map(|p| from.iter().position(|y| y == p).map(|k| to[k])).collect::<Option<_>>()?;
    let h = tr.cx.mk(Const(c, ls));
    Some((tr.cx.apps(h, &[&args[..], &to[from.len()..]].concat()), ps.iter().position(|&p| p == a[step - 1])?))
}

struct Plan { ind: Name, go: Option<Name>, /** the recursor at its parameters, motive and minor premises */ rec: E, me: E, n: usize, k: usize, pprod: Name }
enum Step { Leaf(E), Split(E) }
enum Pair { Both(E, E), /** the indices and the value */ At(Vec<E>), Stuck(E), No }
pub fn iota(cx: &mut Cx, d: &Rec, c: Name, ls: Ls, xs: &[E]) -> Option<E> {
    let (k, fs) = cx.spine(*xs.get(d.major())?);
    let Const(k, _) = cx.n(k) else { return None };
    let rule = d.rules.iter().find(|r| r.ctor == k)?;
    let Kind::Ctor { params, fields, .. } = decl(k).kind else { return None };
    if fs.len() != params + fields { return None }
    let own = cx.ls(ls);
    let f = cx.import(rule.rhs, &decl(c).levels, &own);
    Some(cx.beta(f, &[&xs[..d.params + d.motives + d.minors], &fs[params..], &xs[d.major() + 1..]].concat()))
}
impl Plan {
    fn projection(&self, cx: &Cx, e: E) -> Option<(u32, E, Vec<E>)> {
        let (h, xs) = cx.spine(e);
        match cx.n(h) {
            Proj(s, i, x) if s == self.pprod => Some((i, x, xs)),
            Const(c, _) if xs.len() >= 3 && matches!(show(c), "PProd.fst" | "PProd.snd") => Some(((show(c) == "PProd.snd") as u32, xs[2], xs[3..].to_vec())),
            _ => None,
        }
    }
    /// stop: the recursor stays as it is.
    fn pair(&self, cx: &mut Cx, e: E, stop: bool) -> Pair {
        let e = cx.head_beta(e);
        if let Some((i, x, xs)) = self.projection(cx, e) {
            return match self.pair(cx, x, false) { Pair::Both(a, b) => { let r = cx.beta(if i == 0 { a } else { b }, &xs); self.pair(cx, r, stop) } Pair::At(t) if i == 1 => Pair::Stuck(t[self.k]), Pair::Stuck(t) => Pair::Stuck(t), _ => Pair::No };
        }
        let (h, xs) = cx.spine(e);
        let Const(c, ls) = cx.n(h) else { return Pair::No };
        if show(c) == "PProd.mk" && xs.len() == 4 { return Pair::Both(xs[2], xs[3]) }
        if Some(c) == self.go { let v = cx.const_value(c, ls).unwrap(); let r = cx.beta(v, &xs); return self.pair(cx, r, stop) }
        let Kind::Rec(d) = &decl(c).kind else { return Pair::No };
        if xs.len() != d.major() + 1 || xs.len() <= self.k || cx.apps(h, &xs[..xs.len() - 1 - self.k]) != self.rec { return Pair::No }
        let t = xs[xs.len() - 1 - self.k..].to_vec();
        if stop { return Pair::At(t) }
        match iota(cx, d, c, ls, &xs) { Some(r) => self.pair(cx, r, false), None => Pair::At(t) }
    }
    /// The function at t, as λs over its other arguments.
    fn at(&self, cx: &mut Cx, t: &[E], xs: &[E]) -> Option<E> {
        let f = cx.apps(self.me, t);
        if xs.len() + t.len() >= self.n { return Some(cx.apps(f, xs)) }
        if cx.loose(f) > 0 { return None }
        let mut b = cx.local_type(self.me);
        for _ in t { let Pi(_, r) = cx.n(b) else { return None }; b = r }
        let b = cx.inst(b, t);
        let b = cx.head_beta(b);
        let top = cx.above(&[f, b]);
        let (ys, _) = cx.open_pis(b, top, self.n - t.len());
        let e = cx.apps(f, &ys);
        let e = cx.bind(Lam, &ys, e);
        Some(cx.beta(e, xs))
    }
    /// e with calls for the results below. Err: this variable is to be split first.
    fn resolve(&self, cx: &mut Cx, e: E, seen: &mut Map<E, E>) -> Result<E, Option<E>> {
        if let Some(&r) = seen.get(&e) { return Ok(r) }
        deep();
        let r = 'r: {
            if let Some((i, x, xs)) = self.projection(cx, e) {
                match self.pair(cx, x, i == 0) {
                    Pair::Stuck(t) => return Err(Some(t)),
                    Pair::Both(a, b) => { let r = cx.beta(if i == 0 { a } else { b }, &xs); break 'r self.resolve(cx, r, seen)? }
                    Pair::At(t) => {
                        if i == 1 { return Err(Some(t[self.k])) }
                        let mut ys = vec![];
                        for x in xs { ys.push(self.resolve(cx, x, seen)?) }
                        break 'r self.at(cx, &t, &ys).ok_or(None)?;
                    }
                    Pair::No => {}
                }
            }
            if e == self.rec { return Err(None) }
            match cx.n(e) {
                LetLocal(_, _, i) if cx.lets[i as usize].1 == ALT => { let v = cx.lets[i as usize].0; self.resolve(cx, v, seen)? }
                App(..) if matches!(cx.n(cx.head(e)), LetLocal(..)) => { let (h, xs) = cx.spine(e); let LetLocal(_, _, i) = cx.n(h) else { unreachable!() }; let v = cx.lets[i as usize].0; let r = cx.beta(v, &xs); self.resolve(cx, r, seen)? }
                n => { let mut bad = None; let m = n.map(|x, _| match self.resolve(cx, x, seen) { Ok(y) => y, Err(w) => { bad = bad.or(Some(w)); x } }); if let Some(w) = bad { return Err(w) } cx.remk(e, m) }
            }
        };
        seen.insert(e, r);
        Ok(r)
    }
    fn step(&self, tr: &mut Tr, mut e: E, vars: &[E]) -> Option<Step> {
        for _ in 0..200 {
            let (h, xs) = tr.cx.spine(e);
            e = match tr.cx.n(h) {
                Lam(..) if !xs.is_empty() => tr.cx.beta(h, &xs),
                LetLocal(..) if tr.cx.tag(h) == ALT => { let r = crate::rec::alternative_at(tr, h, &xs); return self.leaf(tr, r, vars) }
                Const(c, ls) => match &decl(c).kind {
                    Kind::Rec(d) if xs.len() > d.major() => match iota(&mut tr.cx, d, c, ls, &xs) {
                        Some(r) => r,
                        None if d.indices == 0 && vars.contains(&xs[d.major()]) && !tr.cx.is_proof(xs[d.major()]) => return Some(Step::Split(xs[d.major()])),
                        None => return self.leaf(tr, e, vars),
                    },
                    Kind::Def(..) if show(c).ends_with("._f") && crate::base::all(c).is_empty() => { let v = tr.cx.const_value(c, ls)?; tr.cx.beta(v, &xs) }
                    _ if show(c) == "False.elim" && xs.len() > 2 || show(c) == "absurd" && xs.len() > 4 => {
                        let t = tr.cx.quiet(|cx| cx.infer(e));
                        let t = tr.cx.head_beta(t);
                        let l = tr.cx.quiet(|cx| cx.sort_of(t));
                        let r = if xs.len() > 4 && show(c) == "absurd" { tr.cx.call("absurd", &[l], &[xs[0], t, xs[2], xs[3]]) } else { tr.cx.call("False.elim", &[l], &[t, xs[1]]) };
                        return self.leaf(tr, r, vars);
                    }
                    _ if self.pushed(tr, c, ls, &xs, vars).is_some() => { let r = self.pushed(tr, c, ls, &xs, vars).unwrap(); return self.leaf(tr, r, vars) }
                    _ => match crate::rec::unfold_cases(tr, c, ls, &xs, true) { Some(r) => r, None => return self.leaf(tr, e, vars) },
                },
                _ => return self.leaf(tr, e, vars),
            };
        }
        None
    }
    /// Cases on what is not split, with the further arguments put into the branches.
    fn pushed(&self, tr: &mut Tr, c: Name, ls: Ls, xs: &[E], vars: &[E]) -> Option<E> {
        let Kind::Ind(i) = &decl(find(show(c).strip_suffix(".casesOn")?)?).kind else { return None };
        let n = i.params + 2 + i.ctors.len();
        if i.indices > 0 || xs.len() <= n || vars.contains(&xs[i.params + 1]) || tr.cx.is_ctor_app(xs[i.params + 1]) { return None }
        let Lam(d, mut m) = tr.cx.n(xs[i.params]) else { return None };
        let rest = &xs[n..];
        for &a in rest {
            let Pi(dom, b) = tr.cx.n(m) else { return None };
            if tr.cx.loose(dom) > 0 { return None }
            let top = tr.cx.above(xs);
            let y = tr.cx.local(top, d, DATA);
            let b = tr.cx.inst(b, &[y, a]);
            m = tr.cx.abstr(b, &[y]);
        }
        let motive = tr.cx.remk(xs[i.params], Lam(d, m));
        let l = { let r = tr.cx.inst(m, &[xs[i.params + 1]]); tr.cx.quiet(|cx| cx.sort_of(r)) };
        let mut ys = [&xs[..i.params], &[motive, xs[i.params + 1]]].concat();
        for (j, &k) in i.ctors.iter().enumerate() {
            let Kind::Ctor { fields, .. } = decl(k).kind else { return None };
            let (mut f, mut zs, mut nodes, top) = (xs[i.params + 2 + j], vec![], vec![], tr.cx.above(xs));
            for _ in 0..fields { let Lam(a, b) = tr.cx.n(f) else { return None }; let z = tr.cx.local(top + zs.len() as u32, a, DATA); nodes.push(f); zs.push(z); f = tr.cx.inst(b, &[z]) }
            let b = tr.cx.beta(f, rest);
            let b = match self.step(tr, b, &[])? { Step::Leaf(b) => b, _ => return None };
            let r = tr.cx.bind(Lam, &zs, b);
            let mut w = r;
            for n in nodes { if let Some(&h) = tr.cx.binder.get(&n) { tr.cx.binder.entry(w).or_insert(h); } let Lam(_, b) = tr.cx.n(w) else { break }; w = b }
