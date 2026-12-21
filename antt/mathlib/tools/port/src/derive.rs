// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A DecidableEq that Lean derived, by antt's hlevel.
use crate::env::*;
use crate::level::ItemId;
use crate::out::*;
use crate::term::{N::*, *};
use crate::tr::Tr;
use crate::util::*;


/// From antt's Discrete to DecidableEq, and back.
pub fn ways(t: &mut Tr, item: ItemId) -> Vec<Slot> {
    if show(crate::level::item_mask(item).0) != "DecidableEq" || crate::level::is_copy(item) { return vec![] }
    let u = crate::level::level_params(item)[0].clone();
    let [eq, dec, yes, no, cases] = [item, named("Decidable"), named("Decidable.isTrue"), named("Decidable.isFalse"), named("Decidable.falseTrueCases")].map(|c| { let n = t.name(c, "main"); t.l.o.global(&n, "") });
    let native = t.sig(named("Decidable.isFalse")).params[1].kind != crate::sig::PK::Proof(crate::sig::EL);
    let o = &mut t.l.o;
    let (a, c, d) = (o.new_var("α", 2), o.new_var("c", 3), o.new_var("d", 4));
    let (av, dv, ty) = (o.var(a), o.var(d), o.univ(&u));
    let (discrete, coded) = (o.call("Prim.Discrete", &u, &[av]), o.call("Coded", &u, &[av]));
    let AN::Global(n, _) = o.n(eq) else { unreachable!() };
    let eq = { let n = o.text(n).to_string(); o.call(&n, &u, &[av]) };
    let g = ["◌≡ᵖ◌", "in_eq", "out_eq", "in_not", "out_not", "eq_of_discrete", "Dec", "Path"].map(|n| o.global(n, ""));
    let (not, by) = if native { ("", &g[5..6]) } else { ("$g ", &[g[3], g[5]][..]) };
    let to = o.raw(&format!("c λ a b. elim ($ a b) as (λ _. $g ($g a b)) [ yes e ↦ $g ($g e) | no n ↦ $g ({not}λ e. n ($g $ a b e)) ]"), &[&[dv, dec, g[0], yes, g[1], no], by, &[dv]].concat());
    let from = o.raw("c λ a b. $g {motive = λ _. $g ($g $ a b)} (λ n. no λ e. $g n ($g e)) (λ e. yes ($g e)) ($ a b)", &[cases, g[6], g[7], av, g[4], g[1], g[2], dv]);
    let b = |mode, name: &str, var, ty| Binder { mode, name: name.into(), var, ty };
    let slot = |part, binders, result, body| Slot { name: crate::base::item_name(item, part), lean: String::new(), kind: "def", levels: vec![u.clone()], binders, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 };
    vec![slot("of_discrete", vec![b(Mode::Implicit, "α", a, ty), b(Mode::Explicit, "d", d, discrete)], eq, to),
        slot("discrete", vec![b(Mode::Implicit, "α", a, ty), b(Mode::Inst, "c", c, coded), b(Mode::Explicit, "d", d, eq)], discrete, from)]
}

/// The body of the derived constant c at xs, whose value is v and whose type is r.
pub fn body(t: &mut Tr, c: Name, xs: &[E], v: E, r: E, has: &[Binder]) -> Option<A> {
    let mut last = show(c).rsplit('.');
    let (a, b) = (last.next()?, last.next().unwrap_or(""));
    let Kind::Def(raw, _) = decl(c).kind else { return None };
    let fun = a == "decEq" && b.starts_with("instDecidableEq");
    if !fun && !(a.starts_with("instDecidableEq") && env().names_any(raw, |k| show(k).ends_with(".ctorIdx"))) { return None }
    let ty = if fun { t.cx.local_type(*xs.last()?) } else { t.cx.spine(r).1[0] };
    let (h, ps) = t.cx.spine(ty);
    let Const(s, ls) = t.cx.n(h) else { return None };
    let Kind::Ind(i) = &decl(s).kind else { return None };
    if i.indices > 0 || i.all.len() > 1 || !crate::base::all(s).is_empty() || crate::base::twin(s).is_some() || decl(c).module == decl(named("DecidableEq")).module { return None }
    if !fun && i.ctors.iter().any(|&k| !matches!(decl(k).kind, Kind::Ctor { fields: 0, .. })) { return None }
    for &k in &i.ctors {
        let u = t.cx.const_type(k, ls);
