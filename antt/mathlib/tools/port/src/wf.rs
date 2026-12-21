// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Well-founded definitions: eq_def from the fixed point's equation, by the cases that the step makes; and the step in the function form of elim.
use crate::clauses::{iota, pattern, split, Case, CLAUSES};
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

/// The scrutinee of an elim that is a function.
pub const FUNCTION: &str = "\u{1}function";
const FIX: [(&str, &str, usize); 2] = [("WellFounded.fix", "WellFounded.fix_eq", 6), ("WellFounded.Nat.fix", "WellFounded.Nat.fix_eq", 5)];

/// e as a fixed point: the equation at its arguments, and the further arguments.
fn equation(cx: &mut Cx, mut e: E) -> Option<(E, Vec<E>)> {
    for _ in 0..3 {
        let (h, xs) = cx.spine(e);
        let Const(c, ls) = cx.n(h) else { return None };
        if let Some(f) = FIX.iter().find(|f| f.0 == show(c)) {
            if xs.len() < f.2 { return None }
            let g = cx.mk(Const(find(f.1)?, ls));
            return Some((cx.apps(g, &xs[..f.2]), xs[f.2..].to_vec()));
        }
        if !matches!(decl(c).kind, Kind::Def(..)) || !crate::base::all(c).is_empty() { return None }
        let v = cx.const_value(c, ls)?;
        e = cx.beta(v, &xs);
    }
    None
}
/// The variable on which e waits.
fn waits(cx: &mut Cx, mut e: E, vars: &[E]) -> Option<E> {
    for _ in 0..200 {
        let (h, xs) = cx.spine(e);
        e = match cx.n(h) {
            Lam(..) if !xs.is_empty() => cx.beta(h, &xs),
            Let(_, v, b) => { let b = cx.inst(b, &[v]); cx.beta(b, &xs) }
            Const(c, ls) => match &decl(c).kind {
                Kind::Rec(d) if xs.len() > d.major() && d.indices == 0 => match iota(cx, d, c, ls, &xs) { Some(r) => r, None => return Some(xs[d.major()]).filter(|x| vars.contains(x)) },
                Kind::Def(..) if decl(c).matcher || decl(c).aux_rec || show(c).contains("._sparseCasesOn") => { let v = cx.const_value(c, ls)?; cx.beta(v, &xs) }
                _ => return None,
            },
            _ => return None,
        };
    }
    None
}
/// The proof of eq_def, exact and readable.
pub fn eq_def(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], r: E) -> Option<(A, A)> {
    if !show(level::item_mask(item).0).ends_with(".eq_def") || crate::clauses::off(level::item_mask(item).0) { return None }
    let (h, sides) = tr.cx.spine(r);
    if tr.cx.head_const(h) != Some(tr.known.eq) || sides.len() != 3 { return None }
    equation(&mut tr.cx, sides[1])?;
    let Res::Proof(s) = sig.res else { return None };
    let both = [false, true].map(|short| crate::clauses::guarded(tr, |tr| {
        tr.l.rec.on = short;
        let vars: Vec<E> = xs.iter().zip(&sig.params).filter(|x| !matches!(x.1.kind, PK::Type { .. })).map(|x| *x.0).collect();
        let (mut todo, mut out, mut cons, top) = (vec![Case { vars, args: xs.to_vec() }], vec![], vec![], xs.len() as u32 + 1);
        while let Some(case) = todo.pop() {
            if out.len() + todo.len() > 40 { return None }
            let goal = { let e = tr.cx.abstr(r, xs); tr.cx.inst(e, &case.args) };
            let ends = tr.cx.spine(goal).1;
            let (mut p, rest) = equation(&mut tr.cx, ends[1])?;
            let lemma = p;
            for &a in &rest {
                let t = tr.cx.infer(p);
                let ys = tr.cx.spine(t).1;
                let (d, b) = tr.cx.quiet(|cx| cx.ensure_pi(ys[0]));
                let x = tr.fresh(u32::MAX, d, DATA, &[t]);
                let (u, v) = (tr.cx.sort_of(d), { let b = tr.cx.inst(b, &[x]); tr.cx.sort_of(b) });
                let family = tr.cx.mk(Lam(d, b));
                p = tr.cx.call("congrFun", &[u, v], &[d, family, ys[1], ys[2], p, a]);
            }
            let t = tr.cx.infer(p);
            let step = tr.cx.spine(t).1[2];
            let m = tr.cx.mark();
            tr.cx.k.steps = 0;
            let done = tr.soft(step, ends[2]);
            tr.cx.drop_to(m);
            if !done {
                let y = waits(&mut tr.cx, step, &case.vars)?;
                let mut more = split(tr, &case, y, top)?;
                more.reverse();
                todo.extend(more);
                continue;
            }
            tr.l.in_proof = true;
            let body = if short {
                let Const(c, ls) = tr.cx.n(tr.cx.head(lemma)) else { unreachable!() };
                let ((u, s), args, t) = (tr.use_sig(c, ls), tr.cx.spine(lemma).1, tr.cx.const_type(c, ls));
                let (n, k) = (tr.name(u.item, "main"), s.params.iter().take_while(|p| p.mode != Mode::Explicit).count());
                let mut g = tr.l.o.global(&n, "");
                // the codes alone: the goal tells the rest
                let (mut f, mut codes) = (tr.telescope(g, t, &s, &s.takes, &args[..k], false).0, vec![]);
                while let AN::Named(h, m, l, x) = tr.l.o.n(f) { if m == Mode::Inst { codes.push((l, x)) } f = h }
                for &(l, x) in codes.iter().rev() { g = tr.l.o.mk(AN::Named(g, Mode::Inst, l, x)) }
                tr.l.o.raw("c rw $", &[g])
            } else { tr.l.rec.on = false; let b = tr.check(p, goal, s); tr.l.rec.on = short; b };
            tr.l.in_proof = false;
            if case.args == xs { return Some(body) }
            let (mut text, mut vs, mut k) = (String::from("\u{1}"), vec![], 0);
            for (i, q) in sig.params.iter().enumerate() {
                if case.args[i] == xs[i] { for _ in 0..1 + sig.takes[i] as usize { text.push_str(&format!(" @{k}")); k += 1 } continue }
                let w = pattern(tr, case.args[i], &mut vs, &mut cons)?;
                text.push_str(&match q.mode { Mode::Explicit => format!(" {w}"), Mode::Implicit => format!(" {{{}\u{2}=\u{2}{w}}}", q.name), Mode::Inst => format!(" ⦃{}\u{2}=\u{2}{w}⦄", q.name) });
                k += 1;
            }
            let (vs, body) = crate::clauses::bound(tr, &case.args, &vs, body);
            let g = tr.l.o.global(&text, "");
            out.push(tr.l.o.case(g, &"x".repeat(vs.len()), &vs, body));
        }
        let o = &mut tr.l.o;
        let (g, cons): (A, Vec<A>) = (o.global(CLAUSES, ""), cons.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
        Some(o.elim(g, &cons, &out))
    }));
    tr.l.rec.on = false;
    Some((both[0]?, both[1]?))
}
pub enum Next { Leaf(E), Split(E) }
/// e with the matches on constructors carried out, up to one that waits.
/// reached: the first alternative, with its arguments.
pub fn next(cx: &mut Cx, mut e: E, vars: &[E], names: &mut Map<E, Name>, reached: &mut Option<(E, Vec<E>)>) -> Next {
    let mut whole = e;
    for _ in 0..400 {
        let (h, xs) = cx.spine(e);
        e = match cx.n(h) {
            Lam(..) if !xs.is_empty() => cx.beta(h, &xs),
            LetLocal(_, _, i) if cx.lets[i as usize].1 == crate::rec::ALT => {
                let v = cx.lets[i as usize].0;
                if reached.is_none() { *reached = Some((v, xs.clone())) }
                let mut w = v;
                for &x in &xs { let Lam(_, b) = cx.n(w) else { break }; if let Some(&(n, _)) = cx.binder.get(&w).filter(|n| vars.contains(&x) && show(n.0) != "x" && !show(n.0).contains("._@.")) { names.insert(x, n); } w = b }
                whole = cx.beta(v, &xs);
                whole
            }
            Const(c, ls) => match &decl(c).kind {
                Kind::Rec(d) if xs.len() > d.major() && d.indices == 0 => match iota(cx, d, c, ls, &xs) { Some(r) => r, None => return if vars.contains(&xs[d.major()]) { Next::Split(xs[d.major()]) } else { Next::Leaf(whole) } },
                Kind::Def(..) if decl(c).matcher || decl(c).aux_rec || show(c).contains("._sparseCasesOn") => {
                    let (t, v) = (cx.const_type(c, ls), cx.const_value(c, ls).unwrap());
                    let (ps, r) = cx.open_pis(t, 1, usize::MAX);
                    if xs.len() < ps.len() { return Next::Leaf(whole) }
                    // the alternatives are marked, so that it is known when one has been reached
                    let (motive, top, mut ys) = (cx.head(r), cx.above(&xs), xs.clone());
                    for k in 0..ps.len() {
                        let t = cx.local_type(ps[k]);
                        let end = cx.open_pis(t, ps.len() as u32 + 1, usize::MAX).1;
                        if cx.head(end) == motive && cx.head(xs[k]) == xs[k] && !matches!(cx.n(xs[k]), LetLocal(..)) && e == whole { let t = cx.subst(t, &ps[..k], &xs[..k]); ys[k] = cx.let_local(top, t, xs[k], crate::rec::ALT) }
                    }
                    cx.beta(v, &ys)
                }
                _ => return Next::Leaf(whole),
            },
            Local(..) => return Next::Leaf(e),
            _ => return Next::Leaf(whole),
        };
    }
    Next::Leaf(whole)
}
/// The value of a matcher that has a default, by whole cases: the default stands at each constructor that is left.
pub fn whole_cases(tr: &mut Tr, c: Name, ls: Ls) -> Option<E> {
    // Lean's own cases stay where something names them that is not made again
    static KEPT: std::sync::LazyLock<Set<Name>> = std::sync::LazyLock::new(|| {
        let sparse: Vec<bool> = env().names.iter().map(|s| s.rsplit('.').next().unwrap().starts_with("_sparseCasesOn")).collect();
        let named: Set<Name> = env().decls.iter().flatten().flat_map(|d| {
        let (s, v) = (show(d.name), match d.kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => v, _ => return vec![] });
        if d.matcher || s.contains("._sparseCasesOn") || s.ends_with(".splitter") || s.contains(".match_") && s.rsplit('.').next().unwrap().starts_with("eq_") { return vec![] }
        if !env().names_any(v, |k| sparse[k as usize]) { return vec![] }
        env().constants(v).into_iter().filter(|&k| sparse[k as usize]).collect()
        }).collect();
        // and so do those of the same type, which Lean compares with them
        let mut cx = Cx::default();
        let mut of = |k: Name| { let ls: Vec<L> = (0..decl(k).levels.len()).map(|i| cx.lmk(LN::Param(i as Name + 1))).collect(); cx.import(decl(k).ty, &decl(k).levels, &ls) };
        let types: Set<E> = named.iter().map(|&k| of(k)).collect();
        env().decls.iter().flatten().map(|d| d.name).filter(|&k| show(k).rsplit('.').next().unwrap().starts_with("_sparseCasesOn") && types.contains(&of(k))).collect()
    });
    if !crate::rec::has_default(c) || crate::clauses::off(c) || matches!(decl(c).kind, Kind::Def(v, _) if env().constants(v).iter().any(|k| KEPT.contains(k))) { return None }
    fn tree(tr: &mut Tr, e: E, t: E, vars: &[E], fuel: &mut u32) -> Option<E> {
        *fuel = fuel.checked_sub(1)?;
        let y = match next(&mut tr.cx, e, vars, &mut Map::default(), &mut None) { Next::Leaf(e) => return matches!(tr.cx.n(tr.cx.head(e)), Local(..)).then_some(e), Next::Split(y) => y };
        if vars.iter().any(|&v| { let u = tr.cx.local_type(v); tr.cx.abstr(u, &[y]) != u }) { return None }
        let w = { let u = tr.cx.local_type(y); tr.cx.quiet(|cx| cx.whnf(u)) };
        let (h, ps) = tr.cx.spine(w);
        let Const(j, jl) = tr.cx.n(h) else { return None };
        let top = tr.cx.above(&[&[e, t], vars].concat());
        let mut args = [&ps[..], &[tr.cx.bind(Lam, &[y], t), y]].concat();
        for case in split(tr, &Case { vars: vec![y], args: vec![y] }, y, top)? {
            let (e, t) = (tr.cx.subst(e, &[y], &case.args), tr.cx.subst(t, &[y], &case.args));
            let more: Vec<E> = vars.iter().copied().filter(|&v| v != y).chain(case.vars.iter().copied()).collect();
            let b = tree(tr, e, t, &more, fuel)?;
            args.push(tr.cx.bind(Lam, &case.vars, b));
        }
        let l = tr.cx.sort_of(t);
        let f = tr.cx.konst(find(&format!("{}.casesOn", show(j)))?, &[&[l], &tr.cx.ls(jl)[..]].concat());
        Some(tr.cx.apps(f, &args))
    }
    let (t, v) = (tr.cx.const_type(c, ls), tr.cx.const_value(c, ls)?);
    let (xs, r) = tr.cx.open_pis(t, 1, usize::MAX);
    let (e, vars) = (tr.cx.beta(v, &xs), tr.cx.spine(r).1);
    let m = tr.cx.mark();
    let b = attempt(|| tree(tr, e, r, &vars, &mut 80)).ok().flatten();
    tr.cx.drop_to(m);
    Some(tr.cx.bind(Lam, &xs, b?))
}
/// An equation of such a match, by cases: refl, or a hypothesis that rules the case out.
pub fn eq_by_cases(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], r: E) -> Option<(A, A)> {
    let c = level::item_mask(item).0;
    let Kind::Thm(v) = decl(c).kind else { return None };
