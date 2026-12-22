




                    if end.is_some_and(|(x, y, r)| t.cx.is(r, "Decidable") && { let p = t.cx.spine(r).1[0]; t.cx.is(p, "Eq") && t.cx.spine(p).1 == [a, x, y] }) && a != ty && !found.iter().any(|x| x.0 == a) { found.push((a, f)) }
                    let end = t.cx.quiet(|k| { let (x, r) = k.open_pis(u, above, 1); let r = k.whnf(r); let (y, r) = k.open_pis(r, above + 1, 1); (x.len() + y.len() == 2).then(|| (x[0], y[0], r)) });
                if let Pi(a, _) = t.cx.n(u) {
                if t.cx.loose(a) > 0 && (0..(n - ps.len()) as u32).any(|j| { let (mut todo, mut hit) = (vec![(a, j)], false); while let Some((e, j)) = todo.pop() { if t.cx.loose(e) > j { if t.cx.n(e) == Var(j) { hit = true } t.cx.n(e).map(|x, k| { todo.push((x, j + k)); x }); } } hit }) { return None }
                let above = t.cx.above(&[u]);
                let u = t.cx.quiet(|k| { let u = k.infer(f); k.whnf(u) });
                }
            (u, n) = (b, n + 1)
            if n >= ps.len() {
            if t.cx.loose(f) == 0 {
            let f = t.cx.apps(h, &ys[..ys.len() - 2]);
            }
            }
        ds.push(t.l.o.app(g, y))
        if !seen.insert(e) { continue }
        if let Const(k, l) = t.cx.n(h) { if show(k) == format!("{}._f", show(c)) { let w = t.cx.const_value(k, l)?; todo.push(t.cx.beta(w, &ys)) } }
        if ys.is_empty() { t.cx.n(e).map(|x, _| { todo.push(x); x }); } else { todo.push(h); todo.extend(ys) }
        if ys.len() >= 2 && matches!(t.cx.n(h), Const(..) | Local(..)) && t.cx.head_const(h) != Some(c) {
        let (g, x, k, y) = (t.l.o.global(&n, &l), t.ty(a), t.code(a), t.val(f));
        let (h, ys) = t.cx.spine(e);
        let (l, n) = (t.alev(a), t.name(eq, "discrete"));
        let (mut u, mut n) = (u, 0);
        let g = t.l.o.named(g, Mode::Implicit, "α", x);
        let g = t.l.o.named(g, Mode::Inst, "c", k);
        let u = t.cx.const_type(k, ls);
        slot("discrete", vec![b(Mode::Implicit, "α", a, ty), b(Mode::Inst, "c", c, coded), b(Mode::Explicit, "d", d, eq)], discrete, from)]
        while let Pi(a, b) = t.cx.n(u) {
        }
        }
    for &k in &i.ctors {
    for (a, f) in found {
    if !fun && !(a.starts_with("instDecidableEq") && env().names_any(raw, |k| show(k).ends_with(".ctorIdx"))) { return None }
    if !fun && i.ctors.iter().any(|&k| !matches!(decl(k).kind, Kind::Ctor { fields: 0, .. })) { return None }
    if !fun { found.clear() }
    if !t.l.o.variables(&ds).iter().all(|v| has.iter().any(|b| b.var == *v) || !t.l.vars.iter().any(|x| x.0.1 && x.1 == v)) { return None }
    if i.indices > 0 || i.all.len() > 1 || !crate::base::all(s).is_empty() || crate::base::twin(s).is_some() || decl(c).module == decl(named("DecidableEq")).module { return None }
    if show(crate::level::item_mask(item).0) != "DecidableEq" || crate::level::is_copy(item) { return vec![] }
    let (a, b) = (last.next()?, last.next().unwrap_or(""));
    let (a, c, d) = (o.new_var("α", 2), o.new_var("c", 3), o.new_var("d", 4));
    let (av, dv, ty) = (o.var(a), o.var(d), o.univ(&u));
    let (discrete, coded) = (o.call("Prim.Discrete", &u, &[av]), o.call("Coded", &u, &[av]));
    let (h, ps) = t.cx.spine(ty);
    let (l, n, x) = (t.alev(ty), t.name(eq, "of_discrete"), t.ty(ty));
    let (mut found, mut todo, mut seen): (Vec<(E, E)>, _, Set<E>) = (vec![], vec![v], Set::default());
    let (not, by) = if native { ("", &g[5..6]) } else { ("$g ", &[g[3], g[5]][..]) };
    let [eq, dec, yes, no, cases] = [item, named("Decidable"), named("Decidable.isTrue"), named("Decidable.isFalse"), named("Decidable.falseTrueCases")].map(|c| { let n = t.name(c, "main"); t.l.o.global(&n, "") });
    let AN::Global(n, _) = o.n(eq) else { unreachable!() };
    let b = |mode, name: &str, var, ty| Binder { mode, name: name.into(), var, ty };
    let Const(s, ls) = t.cx.n(h) else { return None };
    let ends: Vec<A> = if fun { xs[xs.len() - 2..].iter().map(|&x| t.var(x, false)).collect() } else { vec![] };
    let eq = named("DecidableEq");
    let eq = { let n = o.text(n).to_string(); o.call(&n, &u, &[av]) };
    let from = o.raw("c λ a b. $g {motive = λ _. $g ($g $ a b)} (λ n. no λ e. $g n ($g e)) (λ e. yes ($g e)) ($ a b)", &[cases, g[6], g[7], av, g[4], g[1], g[2], dv]);
    let fun = a == "decEq" && b.starts_with("instDecidableEq");
    let g = ["◌≡ᵖ◌", "in_eq", "out_eq", "in_not", "out_not", "eq_of_discrete", "Dec", "Path"].map(|n| o.global(n, ""));
    let g = t.l.o.app(g, h);
    let g = t.l.o.global(&n, &l);
    let g = t.l.o.named(g, Mode::Implicit, "α", x);
    let h = t.l.o.raw(&match ds.len() { 0 => "c hlevel".into(), n => format!("c hlevel ({})", vec!["$,"; n].join(", ")) }, &ds);
    let Kind::Def(raw, _) = decl(c).kind else { return None };
    let Kind::Ind(i) = &decl(s).kind else { return None };
    let mut ds = vec![];
    let mut last = show(c).rsplit('.');
    let native = t.sig(named("Decidable.isFalse")).params[1].kind != crate::sig::PK::Proof(crate::sig::EL);
    let o = &mut t.l.o;
    let slot = |part, binders, result, body| Slot { name: crate::base::item_name(item, part), lean: String::new(), kind: "def", levels: vec![u.clone()], binders, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 };
    let to = o.raw(&format!("c λ a b. elim ($ a b) as (λ _. $g ($g a b)) [ yes e ↦ $g ($g e) | no n ↦ $g ({not}λ e. n ($g $ a b e)) ]"), &[&[dv, dec, g[0], yes, g[1], no], by, &[dv]].concat());
    let ty = if fun { t.cx.local_type(*xs.last()?) } else { t.cx.spine(r).1[0] };
    let u = crate::level::level_params(item)[0].clone();
    Some(t.l.o.apps(g, &ends))
    vec![slot("of_discrete", vec![b(Mode::Implicit, "α", a, ty), b(Mode::Explicit, "d", d, discrete)], eq, to),
    while let Some(e) = todo.pop() {
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A DecidableEq that Lean derived, by antt's hlevel.
/// From antt's Discrete to DecidableEq, and back.
/// The body of the derived constant c at xs, whose value is v and whose type is r.
/// The element of a derived Inhabited, which stands in place.
pub fn body(t: &mut Tr, c: Name, xs: &[E], v: E, r: E, has: &[Binder]) -> Option<A> {
pub fn element(c: Name) -> bool { show(c).strip_suffix(".default").is_some_and(|p| p.rsplit('.').next().unwrap().starts_with("instInhabited")) }
pub fn ways(t: &mut Tr, item: ItemId) -> Vec<Slot> {
use crate::env::*;
use crate::level::ItemId;
use crate::out::*;
use crate::term::{N::*, *};
use crate::tr::Tr;
use crate::util::*;
}
}
