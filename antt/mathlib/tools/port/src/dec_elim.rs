// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The decompiler's rules for eliminations and introductions. See dec.rs: tr.site(e, "rule") before the work, tr.mark(key, answer) after it.
use crate::env::*;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::rc::Rc;
use std::sync::LazyLock;

#[derive(Default)]
pub struct Memo { pub missing: Option<Set<V>>, /// What the left side binds, if the proof may have helpers; and these
    pub scope: Option<Vec<E>>, pub helpers: Vec<(V, A, A)>, /// The slot of the item's own proof, with its telescope
    pub top: Option<(String, std::sync::Arc<Sig>, Vec<E>)>, /// The elims on a type with no index and no function into itself
    simple_types: Set<A>,  /// Hoisted proofs, decompiled last
    pub later: Vec<(String, E, E, Sh, Vec<V>)>, simple: Map<E, E>, plans: Map<(Name, Ls, bool), Option<Rc<crate::dec_poly::Plan>>> }
impl Memo { pub fn plans(&mut self) -> &mut Map<(Name, Ls, bool), Option<Rc<crate::dec_poly::Plan>>> { &mut self.plans } }

#[derive(Clone, Copy, PartialEq)]
pub enum R { Cases, RecOn, Rec, Inline, Twin(usize), Dite, ByCases, AndI, IffI, ExI, OrI(bool), TrueI, NoNat, NoConf, Aux, Mk, Brec, /** over types (level::plain) */ Plain }
const INLINE: &str = "Exists.elim Or.elim Or.elim3 And.elim Iff.elim Nonempty.elim False.elim absurd Not.elim Nat.recAux Nat.casesAuxOn inferInstance inferInstanceAs \
    Or.intro_left Or.intro_right Function.comp flip Subtype.prop Subtype.coe_prop ExistsUnique.intro Or.by_cases Nat.rec' Function.swap Not.intro And.comm Or.comm Iff.comm \
    Exists.imp' Lean.injEq_helper forall_not_of_not_exists imp_intro not_and_of_not_left not_and_of_not_right Function.mt Nonempty.map PEmpty.elim Empty.elim Sum.elim Function.const";
static RULES: LazyLock<Map<Name, R>> = LazyLock::new(|| {
    let mut m = Map::default();
    let mut put = |s: &str, r| if let Some(c) = find(s) { m.insert(c, r); };
    for s in INLINE.split_whitespace() { put(s, R::Inline) }
    for (i, t) in crate::dec_poly::TWINS.iter().enumerate() { for s in t.0.split(' ') { put(s, R::Twin(i)) } }
    for (s, r) in [("dite", R::Dite), ("Classical.byCases", R::ByCases), ("by_cases", R::ByCases), ("Decidable.byCases", R::ByCases), ("And.intro", R::AndI), ("Iff.intro", R::IffI),
        ("Exists.intro", R::ExI), ("Or.inl", R::OrI(true)), ("Or.inr", R::OrI(false)), ("True.intro", R::TrueI), ("trivial", R::TrueI), ("noConfusion_of_Nat", R::NoNat)] { put(s, r) }
    m
});
pub fn rule(c: Name) -> Option<R> {
    if let Some(&r) = RULES.get(&c) { if !matches!(r, R::Twin(_)) || level::plain(c).is_empty() { return Some(r) } }
    let d = decl(c);
    if d.matcher { return Some(R::Inline) }
    if let Kind::Rec(_) = d.kind { return Some(R::Rec) }
    if let Kind::Ctor { ind, .. } = d.kind { return matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like()).then_some(R::Mk) }
    let s = show(c);
    let last = s.rsplit('.').next().unwrap();
    if d.aux_rec && last == "casesOn" { return Some(R::Cases) }
    if d.aux_rec && last == "recOn" { return Some(R::RecOn) }
    if last == "brecOn" { return Some(R::Brec) }
    if last.starts_with("_sparseCasesOn") { return Some(R::Inline) }
    if last == "noConfusion" { return Some(R::NoConf) }
    if is_aux_proof(c) { return Some(R::Aux) }
    (!level::plain(c).is_empty()).then_some(R::Plain)
}
pub fn ind(c: Name) -> Option<&'static Ind> { if let Kind::Ind(i) = &decl(c).kind { Some(i) } else { None } }
pub fn g(t: &mut Tr, s: &str) -> A { t.l.o.global(s, "") }
/// f {x = a} …
pub fn imps(t: &mut Tr, f: &str, xs: &[(&str, A)]) -> A { let mut r = g(t, f); for &(n, x) in xs { r = t.l.o.named(r, Mode::Implicit, n, x) } r }
fn inst(t: &mut Tr, f: A, n: &str, x: A) -> A { t.l.o.named(f, Mode::Inst, n, x) }
pub fn mentions(t: &Tr, e: E, xs: &[E]) -> bool {
    let Some(low) = xs.iter().map(|&x| t.cx.level(x)).min() else { return false };
    let (mut todo, mut seen) = (vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if t.cx.level(e) < low || !seen.insert(e) { continue }
        if xs.contains(&e) { return true }
        match t.cx.n(e) { Local(_, a, _) | LetLocal(_, a, _) => todo.push(a), n => { n.map(|x, _| { todo.push(x); x }); } }
    }
    false
}
/// The bound variable k stands in e.
fn loose_has(t: &Tr, e: E, k: u32) -> bool {
    if t.cx.loose(e) <= k { return false }
    if let Var(j) = t.cx.n(e) { return j == k }
    if t.cx.loose(e) == k + 1 { return true }
    if let Some(&r) = t.cx.has.borrow().get(&(e, k)) { return r }
    deep();
    let mut r = false;
    t.cx.n(e).map(|x, d| { r = r || loose_has(t, x, k + d); x });
    t.cx.has.borrow_mut().insert((e, k), r);
    r
}
fn bare(t: &Tr, mut a: A) -> A { while let AN::Mark(_, x) = t.l.o.n(a) { a = x } a }
fn is_global(t: &Tr, a: A, s: &str) -> bool { matches!(t.l.o.n(a), AN::Global(x, _) if t.l.o.text(x) == s) }
fn head_a(t: &Tr, mut a: A) -> A { loop { match t.l.o.n(a) { AN::App(f, _) | AN::Named(f, ..) | AN::Mark(_, f) => a = f, _ => return a } } }
fn free(t: &Tr, a: A, v: V) -> bool { t.l.o.depth(a) >= t.l.o.vars[v as usize].depth && t.l.o.variables(&[a]).contains(&v) }
/// The slot takes every code that a names.
pub fn codes_ok(t: &mut Tr, a: A) -> bool {
    if t.l.dec.elim.missing.is_none() {
        let s = t.sig(t.l.item);
        let m = t.l.vars.iter().filter(|(k, _)| k.1 && s.takes.get(t.cx.level(k.0) as usize - 1) == Some(&false) && t.cx.tag(k.0) == UNBUNDLED).map(|x| *x.1).collect();
        t.l.dec.elim.missing = Some(m);
    }
    let m = t.l.dec.elim.missing.as_ref().unwrap();
    m.is_empty() || t.l.o.variables(&[a]).is_disjoint(m)
}
/// λ xs. b, with the names of the locals.
pub fn lams(t: &mut Tr, xs: &[E], b: E) -> E {
    let r = t.cx.bind(Lam, xs, b);
    let mut y = r;
    for x in xs { if let Some(&n) = t.l.hints.get(x) { t.cx.binder.entry(y).or_insert((n, Bi::Explicit)); } let Lam(_, b) = t.cx.n(y) else { break }; y = b }
    r
}

/// The explicit steps between El and the forms, as their short twins.
pub fn short(t: &mut Tr, name: &str, l: &str, xs: &[A]) -> Option<A> {
    let id = |t: &Tr, mut f: A, n: usize| { for _ in 1..n { let AN::Lam(_, b) = t.l.o.n(f) else { return false }; f = b } matches!(t.l.o.n(f), AN::Lam(v, b) if t.l.o.n(b) == AN::Var(v)) };
    let call = |t: &mut Tr, f: &str, l: &str, ns: &[&str], rest: &[A]| { let mut r = t.l.o.global(f, l); for (n, &x) in ns.iter().zip(xs) { r = t.l.o.named(r, Mode::Implicit, n, x) } t.l.o.apps(r, rest) };
    let first = l.split(',').next().unwrap_or("");
    Some(match name {
        "∀ᵖ_elim" => call(t, "◌⬝◌", l, &["α", "p"], &xs[2..]),
        "∀ᵖ_intro" => all_in(t, l, xs).unwrap_or_else(|| call(t, "in_all", l, &["α", "p"], &xs[2..])),
        "≡ᵖ_intro" if is_global(t, head_a(t, xs[3]), "refl") => call(t, "in_refl", l, &["A", "a"], &[]),
        "≡ᵖ_intro" => call(t, "in_eq", l, &["A", "a", "b"], &xs[3..]),
        "≡ᵖ_elim" => {
            let f = call(t, "out_eq", l, &["A"], &[]);
            let f = inst(t, f, "c", xs[1]);
            let f = t.l.o.named(f, Mode::Implicit, "a", xs[2]);
            let f = t.l.o.named(f, Mode::Implicit, "b", xs[3]);
            t.l.o.app(f, xs[4])
        }
        "∧ᵖ_intro" => call(t, "in_and", "", &["p", "q"], &xs[2..]),
        "↔ᵖ_intro" => call(t, "in_iff", "", &["p", "q"], &xs[2..]),
        "∧ᵖ_left" | "∧ᵖ_right" => call(t, if name.ends_with("left") { "◌⬝₀" } else { "◌⬝₁" }, "", &["p", "q"], &xs[2..]),
        "↔ᵖ_mp" | "↔ᵖ_mpr" => { let h = call(t, if name.starts_with('∧') { "out_and" } else { "out_iff" }, "", &["p", "q"], &xs[2..]); t.l.o.proj(h, if name.ends_with("left") || name.ends_with("mp") { "0" } else { "1" }) }
        "¬ᵖ_intro" => call(t, "in_not", "", &["p"], &xs[1..]),
        "¬ᵖ_elim" => call(t, "out_not", "", &["p"], &xs[1..]),
        "⊥ᵖ_elim" => call(t, "out_false", "", &[], xs),
        "⊥ᵖ_intro" => call(t, "in_false", "", &[], xs),
        "⊤ᵖ_intro" => g(t, "in_true"),
        "∃ᵖ_intro" | "∃ᵖ_elim" if id(t, xs[3], 2) => call(t, if name == "∃ᵖ_intro" { "in_exists" } else { "out_ex" }, first, &["α", "p"], &xs[4..]),
        "∨ᵖ_intro" | "∨ᵖ_elim" if id(t, xs[4], 1) && id(t, xs[5], 1) => call(t, if name == "∨ᵖ_intro" { "in_or" } else { "out_or" }, "", &["p", "q"], &xs[6..]),
        _ => return None,
    })
}
/// The steps of Base.Exact.Short and Lean's names for std's lemmas, by the names that a reader knows.
fn plainer(t: &mut Tr, a: A) -> Option<A> {
    let spine = |t: &Tr, mut h: A| { let mut xs = vec![]; while let AN::App(f, x) | AN::Named(f, _, _, x) = t.l.o.n(h) { xs.push(x); h = f } xs.reverse(); if let AN::Global(g, l) = t.l.o.n(h) { Some((t.l.o.text(g).to_string(), t.l.o.text(l).to_string(), xs)) } else { None } };
    if let AN::Ann(u, e) = t.l.o.n(a) {
        let AN::Unfold(k, e) = t.l.o.n(e) else { return None };
        let (g, _, xs) = spine(t, e)?;
        let by = match (g.as_str(), xs.len()) {
            ("ex-con", 2) => { let h = t.l.o.call("∃_imp", "", &[xs[1], xs[0]]); Some(t.l.o.call("in_exists", "", &[h])) }
            ("ex-out-con", 2) => { let h = t.l.o.call("out_ex", "", &xs[..1]); Some(t.l.o.call("∃_imp", "", &[xs[1], h])) }
            ("or-con", 3) => { let h = t.l.o.call("∨_imp", "", &[xs[1], xs[2], xs[0]]); Some(t.l.o.call("in_or", "", &[h])) }
            ("or-out-con", 3) => { let h = t.l.o.call("out_or", "", &xs[..1]); Some(t.l.o.call("∨_imp", "", &[xs[1], xs[2], h])) }
            ("inl-con" | "inr-con", 1) => Some(t.l.o.call(if g == "inl-con" { "or_inl" } else { "or_inr" }, "", &xs)),
            _ => None,
        };
        if let Some(r) = by { let r = t.l.o.mk(AN::Unfold(k, r)); return Some(t.l.o.mk(AN::Ann(u, r))) }
        let AN::App(_, code) = t.l.o.n(u) else { return None };
        let (_, l, ys) = spine(t, code)?;
        let to = match (g.as_str(), xs.len(), ys.len()) { ("all-con", 1, 2) => "∀ᵖ_intro", ("eq-con", 1, 3) => "≡ᵖ_intro", ("and-con", 2, 2) => "∧ᵖ_intro", ("iff-con", 2, 2) => "↔ᵖ_intro", ("not-con", 1, 1) => "¬ᵖ_intro",
            ("ex-in-con", 2, 2) => return Some(t.at("in_ex", &l, &[("{α", ys[0]), ("{p", ys[1]), ("", xs[0]), ("", xs[1])])),
            ("or-l-con" | "or-r-con", 1, 2) => return Some(t.at(if g == "or-l-con" { "in_left" } else { "in_right" }, "", &[("{p", ys[0]), ("{q", ys[1]), ("", xs[0])])),
            _ => return None };
        return short(t, to, &l, &[ys, xs].concat());
    }
    let (g, l, x) = spine(t, a)?;
    Some(match (g.as_str(), x.len()) {
        ("all-at", 1) => t.l.o.call("out_all", "", &x),
        ("not-at", 1) => t.l.o.call("out_not", "", &x),
        ("and-fst" | "and-snd", 1) => t.l.o.call(if g == "and-fst" { "◌⬝₀" } else { "◌⬝₁" }, "", &x),
        ("iff-fst" | "iff-snd", 1) => { let h = t.l.o.call("out_iff", "", &x); t.l.o.proj(h, if g == "iff-fst" { "0" } else { "1" }) }
        ("eq-out", 2) => t.at("out_eq", "", &[("⦃c", x[1]), ("", x[0])]),
        ("out_all", 2) if l.is_empty() => t.l.o.call("◌⬝◌", "", &x),
        ("Eq-trans", 6) => t.at("◌∙◌", &l, &[("{A", x[0]), ("{a", x[1]), ("{b", x[2]), ("{c", x[3]), ("", x[4]), ("", x[5])]),
        ("congr_arg", 6) => t.at("ap", &l, &[("{A", x[0]), ("{B", x[1]), ("", x[4]), ("{x", x[2]), ("{y", x[3]), ("", x[5])]),
        ("Eq-symm", 4) => t.at("sym", &l, &[("{A", x[0]), ("{a", x[1]), ("{b", x[2]), ("", x[3])]),
        ("Eq-refl" | "rfl", 2) => t.at("refl", &l, &[("{A", x[0]), ("{a", x[1])]),
        ("funext", 5) => t.at("fun_ext", &l, &[("{A", x[0]), ("{B", x[1]), ("{f", x[2]), ("{g", x[3]), ("", x[4])]),
        ("Or-inl" | "Or-inr", 3) => { let (p, q) = (t.l.o.call("El", "", &x[..1]), t.l.o.call("El", "", &x[1..2])); t.at(if g == "Or-inl" { "or_inl" } else { "or_inr" }, "0, 0", &[("{A", p), ("{B", q), ("", x[2])]) }
        ("⊤ᵖ_intro", 0) => g_in_true(t),
        _ => return None,
    })
}
fn g_in_true(t: &mut Tr) -> A { g(t, "in_true") }
/// The same for the steps that a slot's data holds.
pub fn shorten(t: &mut Tr, s: &mut Slot) {
    fn go(t: &mut Tr, a: A, seen: &mut Map<A, A>) -> A {
        if a == NONE { return a }
        if let Some(&r) = seen.get(&a) { return r }
        deep();
        let (n, mut xs) = (t.l.o.n(a), vec![]);
        t.l.o.parts(n, |x| xs.push(x));
        for x in xs { go(t, x, seen); }
        let m = t.l.o.map(n, &mut |_, x| seen[&x]);
        let mut r = if m == n { a } else { t.l.o.mk(m) };
        let (mut h, mut xs) = (r, vec![]);
        while let AN::App(f, x) = t.l.o.n(h) { xs.push(x); h = f }
        xs.reverse();
        if let AN::Global(g, l) = t.l.o.n(h) {
            let (g, l) = (t.l.o.text(g).to_string(), t.l.o.text(l).to_string());
            let n = match g.as_str() { "⊥ᵖ_intro" | "⊥ᵖ_elim" => 1, "¬ᵖ_intro" | "¬ᵖ_elim" => 2, "∀ᵖ_intro" | "∧ᵖ_left" | "∧ᵖ_right" | "↔ᵖ_mp" | "↔ᵖ_mpr" => 3,
                "∀ᵖ_elim" | "≡ᵖ_intro" | "∧ᵖ_intro" | "↔ᵖ_intro" => 4, "≡ᵖ_elim" | "∃ᵖ_intro" | "∃ᵖ_elim" => 5, "∨ᵖ_intro" | "∨ᵖ_elim" => 7, _ => usize::MAX };
            if n == xs.len() {
                if g == "≡ᵖ_intro" && matches!(t.l.o.n(xs[3]), AN::Lam(_, b) if b == xs[1] || b == xs[2]) { xs[3] = t.l.o.global("refl", "") }
                if let Some(u) = short(t, &g, &l, &xs) { r = u }
            }
        }
        if let Some(u) = plainer(t, r) { r = u }
        seen.insert(a, r);
        r
    }
    let mut r = s.clone();
    if attempt(|| {
        let seen = &mut Map::default();
        for b in &mut r.binders { b.ty = go(t, b.ty, seen) }
        r.result = go(t, r.result, seen);
        if let Body::Term(b) = &mut r.body { *b = go(t, *b, seen) }
    }).is_ok() { *s = r }
}
/// in_all λ a. in_all λ b. … as in_all₂ λ a b. …
fn all_in(t: &mut Tr, l: &str, xs: &[A]) -> Option<A> {
    let AN::Lam(v, b) = t.l.o.n(xs[2]) else { return None };
    let AN::App(mut f, body) = t.l.o.n(b) else { return None };
    let (mut ys, AN::Lam(..)) = (vec![], t.l.o.n(body)) else { return None };
    while let AN::Named(h, _, _, y) = t.l.o.n(f) { ys.push(t.l.o.lam(v, y)); f = h }
    let AN::Global(n, ls) = t.l.o.n(f) else { return None };
    if !t.l.o.text(n).starts_with("in_all") || ys.len() > 6 { return None }
    let (k, ls) = (ys.len(), format!("{l}, {}", t.l.o.text(ls)));
    ys.push(xs[0]);
    let mut r = t.l.o.global(["in_all₂", "in_all₃", "in_all₄", "in_all₅", "in_all₆"][k - 2], &ls);
    for (i, &y) in ys.iter().rev().enumerate() { r = t.l.o.named(r, Mode::Implicit, if i == k { "p" } else { ["α", "β", "γ", "δ", "ε", "ζ"][i] }, y) }
    let body = t.l.o.lam(v, body);
    Some(t.l.o.app(r, body))
}
/// The level of form_ty s p, as a sort.
pub fn form_sort(t: &mut Tr, s: Sh, p: E) -> L { let z = t.cx.lzero(); t.form_sort(s, p).unwrap_or_else(|| t.cx.lsucc(z)) }
/// The instance of Mere for the form s of p.
pub fn mere(t: &mut Tr, s: Sh, p: E) -> Option<A> {
    let (s, p) = t.not_as_pi(s, p);
    let sh = t.shape(s);
    let p = if matches!(sh, Shape::El | Shape::Rec) { p } else { t.view(p) };
    let xs = t.cx.spine(p).1;
    let pi = |t: &mut Tr, a: A, v: V, c: Sh, b: E| { let (f, m) = (t.form_ty(c, b), mere(t, c, b)?); let (f, m) = (t.l.o.lam(v, f), t.l.o.lam(v, m)); Some(t.at("Π_mere", "", &[("{α", a), ("{P", f), ("⦃a", m)])) };
    Some(match sh {
        Shape::El => { let c = t.val(p); t.at("El-mere", "", &[("{p", c)]) }
        Shape::True => g(t, "Unit-mere"),
        Shape::False => g(t, "⊥_mere"),
        Shape::Ex(_) => { let f = t.form_ty(s, p); let AN::App(_, a) = t.l.o.n(f) else { unreachable!() }; t.at("∥∥₁_mere", "", &[("{A", a)]) }
        Shape::Or(a, b) => { let r = [t.form_ty(a, xs[0]), t.form_ty(b, xs[1])]; let a = t.l.o.call("◌⊎◌", "", &r); t.at("∥∥₁_mere", "", &[("{A", a)]) }
        Shape::Path => { let (c, (l, a, x, y)) = (t.code(xs[0]), t.ends(&xs)); if !codes_ok(t, c) { return None } t.at("≡_mere", &l, &[("{A", a), ("{a", x), ("{b", y), ("⦃c", c)]) }
        Shape::And(a, b) => { let r = [("{P", t.form_ty(a, xs[0])), ("{Q", t.form_ty(b, xs[1])), ("⦃a", mere(t, a, xs[0])?), ("⦃b", mere(t, b, xs[1])?)]; t.at("×_mere", "", &r) }
        Shape::Iff(a, b) => {
            let (u, w, v) = (t.form_ty(a, xs[0]), t.form_ty(b, xs[1]), t.l.o.blank());
            let r = [("{P", t.l.o.mk(AN::Pi(Mode::Explicit, v, u, w))), ("{Q", t.l.o.mk(AN::Pi(Mode::Explicit, v, w, u))), ("⦃a", pi(t, u, v, b, xs[1])?), ("⦃b", pi(t, w, v, a, xs[0])?)];
            t.at("×_mere", "", &r)
        }
        Shape::Pi(d, c) => {
            let Pi(a, b) = t.cx.n(p) else { unreachable!() };
            let x = t.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
            let (b, v, ta) = (t.cx.inst(b, &[x]), t.v(x, false), match d { Some(d) => t.form_ty(d, a), None => t.ty(a) });
            pi(t, ta, v, c, b)?
        }
        Shape::Rec => t.form_inst(p, "mere"),
        Shape::Var => { let m = t.plain_at(p, true); if !codes_ok(t, m) { return None } m }
        Shape::Not(_) => unreachable!(),
    })
}
/// The inside of a record of one field that was just made.
fn unwrapped(t: &Tr, a: A) -> Option<A> {
    match t.l.o.n(bare(t, a)) {
        AN::Ann(_, r) => unwrapped(t, r),
        AN::Record(_, xs) => { let xs = &t.l.o.lists[xs as usize]; (xs.len() == 1).then(|| xs[0]) }
        AN::App(f, x) if is_global(t, head_a(t, f), DEC) => Some(x),
        _ => None,
    }
}
const DEC: &str = "dec";
const CC: &str = "c$g only ($,)";
/// No look-up finds the code of an iff.
fn has_iff(t: &mut Tr, s: Sh) -> bool {
    match t.shape(s) {
        Shape::Iff(..) | Shape::Var => true,
        Shape::Pi(d, c) => d.is_some_and(|d| has_iff(t, d)) || has_iff(t, c),
        Shape::And(a, b) | Shape::Or(a, b) => has_iff(t, a) || has_iff(t, b),
        Shape::Not(a) | Shape::Ex(a) => has_iff(t, a),
        _ => false,
    }
}
fn iff(t: &mut Tr, name: &'static str, x: A, s: Sh, p: E) -> Option<A> {
    let Shape::Iff(a, b) = t.shape(s) else { return None };
    if has_iff(t, a) || has_iff(t, b) { return None }
    let (k, xs) = (t.site(p, name)?, t.cx.spine(p).1);
    let r = t.by_enc2(name, a, xs[0], b, xs[1], &[x]).filter(|&r| codes_ok(t, r))?;
    Some(t.mark(k, r))
}
fn flat(sh: Shape) -> bool { match sh { Shape::Pi(d, c) => d.unwrap_or(EL) == EL && c == EL, Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => a == EL && b == EL, Shape::Not(a) | Shape::Ex(a) => a == EL, _ => false } }
/// One call between the shape s and El.
fn one_call(t: &mut Tr, x: A, s: Sh, p: E, enc: bool) -> Option<A> { across(t, x, s, p, enc).or_else(|| flat(t.shape(s)).then(|| t.across(x, s, p, enc))) }
/// At the head of Tr::across.
pub fn across(t: &mut Tr, x: A, s: Sh, p0: E, enc: bool) -> Option<A> {
    let sh = t.shape(s);
    let p0 = if sh == Shape::Rec { t.unalias(p0) } else { p0 };
    if sh == Shape::Rec && t.cx.head_const(p0).is_none() { crate::fail!("dec", "no record") }
    let one = |t: &Tr| !matches!(ind(t.cx.head_const(p0).unwrap()), Some(i) if i.structure_like());
    let flat = flat(sh);
    if enc {
        match (sh, t.l.o.n(bare(t, x))) {
            (Shape::El | Shape::True | Shape::False | Shape::Path, _) => return None,
            (Shape::Rec, _) if one(t) => return unwrapped(t, x),
            (Shape::And(a, b), AN::Tuple(l)) => {
                let (l, xs) = (t.l.o.lists[l as usize].clone(), t.cx.spine(p0).1);
                let r = [t.val(xs[0]), t.val(xs[1]), t.to_el(l[0], a, xs[0]), t.to_el(l[1], b, xs[1])];
                return Some(t.base("∧ᵖ_intro", "", &r));
            }
            (Shape::Pi(..) | Shape::Not(_) | Shape::Or(..) | Shape::Ex(_), _) if flat => return None,
            _ => {}
        }
        if !t.l.o.inferable(x) { return None }
        if has_iff(t, s) { return iff(t, "enc_iff", x, s, p0) }
        let k = t.site(p0, "enc")?;
        let r = t.enc_term(x, s, p0).filter(|&r| codes_ok(t, r))?;
        return Some(t.mark(k, r));
    }
    if matches!(sh, Shape::El | Shape::True | Shape::False) { return None }
    if flat {
        let p = t.view(p0);
        let xs = t.cx.spine(p).1;
        match sh {
            Shape::Pi(..) => {
                let h = head_a(t, x);
                if is_global(t, h, "enc") { if let Some(r) = t.dec_term(x, s, p0).filter(|&r| codes_ok(t, r)) { return Some(r) } }
                let Pi(a, b) = t.cx.n(p) else { unreachable!() };
                let tag = t.first_tag(a);
                let y = t.fresh(p, a, tag, &[p]);
                let b = t.cx.inst(b, &[y]);
                let (l, ta, vb, v) = (t.alev(a), t.ty(a), t.val(b), t.v(y, false));
                let (vb, f) = (t.l.o.lam(v, vb), t.l.o.global("out_all", &l));
                let f = t.l.o.named(f, Mode::Implicit, "α", ta);
                let f = t.l.o.named(f, Mode::Implicit, "p", vb);
                return Some(t.l.o.app(f, x));
            }
            Shape::And(..) | Shape::Iff(..) => {
                let (u, v) = (t.val(xs[0]), t.val(xs[1]));
                let f = imps(t, if let Shape::And(..) = sh { "out_and" } else { "out_iff" }, &[("p", u), ("q", v)]);
                return Some(t.l.o.app(f, x));
            }
            _ => return None,
        }
    }
    if has_iff(t, s) { return iff(t, "dec_iff", x, s, p0) }
    let k = t.site(p0, "dec")?;
    let r = t.dec_term(x, s, p0).filter(|&r| codes_ok(t, r))?;
    Some(t.mark(k, r))
}
/// The two forms are one type, with ¬ a for a → ⊥.
fn alike(t: &mut Tr, s: Sh, p: E, s2: Sh, p2: E) -> bool {
    let ((s, p), (s2, p2)) = (t.not_as_pi(s, p), t.not_as_pi(s2, p2));
    if s == s2 { return t.same_form(s, p, p2) }
    let (xs, ys) = (t.cx.spine(p).1, t.cx.spine(p2).1);
    match (t.shape(s), t.shape(s2)) {
        (Shape::Pi(d, c), Shape::Pi(d2, c2)) => {
            let (Pi(a, b), Pi(a2, b2)) = (t.cx.n(p), t.cx.n(p2)) else { return false };
            if !match (d, d2) { (Some(d), Some(d2)) => alike(t, d, a, d2, a2), (None, None) => t.soft(a, a2), _ => false } { return false }
            let x = t.fresh(p, a, d.map_or(DATA, proof_tag), &[p, p2]);
            let (b, b2) = (t.cx.inst(b, &[x]), t.cx.inst(b2, &[x]));
            alike(t, c, b, c2, b2)
        }
        (Shape::And(a, b), Shape::And(c, d)) | (Shape::Iff(a, b), Shape::Iff(c, d)) | (Shape::Or(a, b), Shape::Or(c, d)) => alike(t, a, xs[0], c, ys[0]) && alike(t, b, xs[1], d, ys[1]),
        _ => false,
    }
}
/// The pass that decides which Mere a theorem takes; it uses only the rules that the library's signatures were made with.
fn settled(t: &Tr) -> bool { t.l.dec.sure && t.open.is_none() }
pub fn coerce(t: &mut Tr, x: A, s: Sh, p: E, s2: Sh, p2: E) -> Option<A> {
    let m = t.cx.mark();
    if !settled(t) && alike(t, s, p, s2, p2) { return Some(x) }
    t.cx.drop_to(m);
    let mut through;
    match (t.shape(s), t.shape(s2)) {
        (Shape::Rec, Shape::Rec) => { let (q, q2) = (t.view(p), t.view(p2)); ((q, q2) != (p, p2) && t.same_form(s, q, q2)).then_some(x) }
        (Shape::Iff(..), Shape::Iff(..)) | (Shape::And(..), Shape::And(..)) | (Shape::Ex(_), Shape::Ex(_)) | (Shape::Or(..), Shape::Or(..)) | (Shape::Pi(..), Shape::Pi(..))
            if t.l.o.inferable(x) && !matches!(t.l.o.n(bare(t, x)), AN::Ann(..)) && t.site(p2, "through").is_some() && { through = (|| { let h = one_call(t, x, s, p, true)?; if !t.soft(p, p2) { return None } one_call(t, h, s2, p2, false) })().filter(|&r| !matches!(t.shape(s), Shape::Pi(..)) || !crate::rec::names(&t.l.o, r, &["Π_proof_encodes"])); through.is_some() } => through,
        (Shape::Iff(..), Shape::Iff(..)) | (Shape::And(..), Shape::And(..)) if !t.l.dec.sure && t.l.o.inferable(x) && matches!(t.l.o.n(bare(t, x)), AN::App(..) | AN::Named(..)) => {
            let h = t.fresh_over(u32::MAX, p, proof_tag(s), &[p, p2], x);
            let (v, y, any) = (t.v(h, false), t.var(h, false), g(t, "_"));
            let r = t.coerce(y, s, p, s2, p2);
            Some(t.l.o.mk(AN::Let(v, any, x, r)))
        }
        (Shape::Ex(a), Shape::Ex(b)) => {
            let (xs, ys) = (t.cx.spine(p).1, t.cx.spine(p2).1);
            if !t.soft(xs[0], ys[0]) { return None }
            let tag = t.first_tag(xs[0]);
            let y = t.fresh(ys[1], xs[0], tag, &[p, p2]);
            let (q, q2, v) = (t.cx.beta(xs[1], &[y]), t.cx.beta(ys[1], &[y]), t.v(y, false));
            let f = t.over(a, q, &[p, p2, y], None, |t, h| t.coerce(h, a, q, b, q2));
            let fs = [f, t.form_ty(a, q), t.form_ty(b, q2)].map(|f| t.l.o.lam(v, f));
            let ty = t.ty(xs[0]);
            let h = imps(t, "∃_imp", &[("α", ty), ("p", fs[1]), ("q", fs[2])]);
            Some(t.l.o.apps(h, &[fs[0], x]))
        }
        (Shape::Or(a, b), Shape::Or(c, d)) => {
            let (xs, ys) = (t.cx.spine(p).1, t.cx.spine(p2).1);
            let [f, h] = [(a, c, 0), (b, d, 1)].map(|(a, c, i)| t.over(a, xs[i], &[p, p2], None, |t, h| t.coerce(h, a, xs[i], c, ys[i])));
            let ts = [t.form_ty(a, xs[0]), t.form_ty(c, ys[0]), t.form_ty(b, xs[1]), t.form_ty(d, ys[1])];
            let k = imps(t, "∨_imp", &[("a", ts[0]), ("c", ts[1]), ("b", ts[2]), ("d", ts[3])]);
            Some(t.l.o.apps(k, &[f, h, x]))
        }
        _ => None,
    }
}

/// An eliminator at its arguments.
#[derive(Clone)]
pub struct Cases { c: Name, ls: Ls, how: R, pub ind: Name, pub ps: Vec<E>, pub motive: E, pub idx: Vec<E>, pub major: E, pub minors: Vec<E>, pub extra: Vec<E> }
impl Cases {
    pub fn of(t: &mut Tr, c: Name, ls: Ls, how: R, xs: &[E]) -> Option<Cases> {
        let i = match &decl(c).kind { Kind::Rec(r) => { if r.motives != 1 { return None } r.ind } _ => find(show(c).rsplit_once('.')?.0)? };
        let d = ind(i)?;
        if how == R::RecOn && (d.all.len() != 1 || d.nested > 0) { return None }
        let (p, n, k) = (d.params, d.indices, d.ctors.len());
        if xs.len() < p + 2 + n + k { return None }
        let (idx, minors) = if how == R::Rec { (p + 1 + k, p + 1) } else { (p + 1, p + 2 + n) };
        let motive = t.cx.head_beta(xs[p]);
        Some(Cases { c, ls, how, ind: i, ps: xs[..p].to_vec(), motive, idx: xs[idx..idx + n].to_vec(), major: xs[idx + n], minors: xs[minors..minors + k].to_vec(), extra: xs[p + 2 + n + k..].to_vec() })
    }
    pub fn term(&self, t: &mut Tr) -> E {
        let f = t.cx.mk(Const(self.c, self.ls));
        let m = [&self.idx[..], &[self.major]].concat();
        let xs = if self.how == R::Rec { [&self.ps[..], &[self.motive], &self.minors, &m, &self.extra].concat() } else { [&self.ps[..], &[self.motive], &m, &self.minors, &self.extra].concat() };
        t.cx.apps(f, &xs)
    }
    fn fields(&self, k: usize) -> usize { let Kind::Ctor { fields, .. } = decl(ind(self.ind).unwrap().ctors[k]).kind else { unreachable!() }; fields }
    pub fn inductive(&self) -> bool { self.how != R::Cases && ind(self.ind).unwrap().recursive }
    fn levels(&self, t: &mut Tr) -> Ls { let l = t.cx.ls(self.ls); t.cx.levels(&l[l.len() - decl(self.ind).levels.len()..]) }
    pub fn major_type(&self, t: &mut Tr) -> E { let l = self.levels(t); let f = t.cx.mk(Const(self.ind, l)); t.cx.apps(f, &[&self.ps[..], &self.idx].concat()) }
    /// The motive's body, if it names none of its variables.
    fn constant(&self, t: &mut Tr) -> Option<E> {
        let mut b = self.motive;
        for _ in 0..=self.idx.len() { let Lam(_, r) = t.cx.n(b) else { return None }; b = r }
        (t.cx.loose(b) == 0).then_some(b)
    }
}
fn under(t: &Tr, mut e: E, n: usize) -> Option<E> { for _ in 0..n { let Lam(_, b) = t.cx.n(e) else { return None }; e = b } Some(e) }
/// The binder at depth n of e goes; its variable is not used. make: Lam for the first 'lams', then Pi if pi.
fn drop_binder(t: &mut Tr, e: E, n: usize) -> E {
    let (Lam(a, b) | Pi(a, b)) = t.cx.n(e) else { unreachable!() };
    if n == 0 { return lower(t, b, 0) }
    let b = drop_binder(t, b, n - 1);
    t.cx.remk(e, if let Lam(..) = t.cx.n(e) { Lam(a, b) } else { Pi(a, b) })
}
fn lower(t: &mut Tr, e: E, d: u32) -> E {
    if t.cx.loose(e) <= d { return e }
    if let Some(&r) = t.cx.lowered.get(&(e, d)) { return r }
    let m = match t.cx.n(e) { Var(k) => Var(k - 1), n => n.map(|x, k| lower(t, x, d + k)) };
    let r = t.cx.remk(e, m);
    t.cx.lowered.insert((e, d), r);
    r
}
/// Hypotheses that were moved into the motive, and that nothing uses, go. minors: each with the number of its fields.
fn prune(t: &mut Tr, motive: &mut E, bound: usize, minors: &mut [(E, usize)], extra: &mut Vec<E>) -> bool {
    let mut changed = false;
    for j in (0..extra.len()).rev() {
        let Some(m) = drop_pi(t, *motive, bound, j) else { continue };
        let Some(ms) = minors.iter().map(|&(m, n)| drop_arg(t, m, n + j)).collect::<Option<Vec<E>>>() else { continue };
        *motive = m;
        for (m, x) in minors.iter_mut().zip(ms) { m.0 = x }
        extra.remove(j);
        changed = true;
    }
    changed
}
/// The family m of so many variables, without its premise k.
fn drop_pi(t: &mut Tr, m: E, bound: usize, k: usize) -> Option<E> {
    let mut b = under(t, m, bound)?;
    for _ in 0..k { let Pi(_, r) = t.cx.n(b) else { return None }; b = r }
    let Pi(_, r) = t.cx.n(b) else { return None };
    (!loose_has(t, r, 0)).then(|| drop_binder(t, m, bound + k))
}
/// The proof e without its argument j, which goes unused through casts and case analyses.
fn drop_arg(t: &mut Tr, e: E, j: usize) -> Option<E> {
    match t.cx.n(e) {
        Lam(_, b) if j == 0 => return (!loose_has(t, b, 0)).then(|| lower(t, b, 0)),
        Lam(a, b) => { let b = drop_arg(t, b, j - 1)?; return Some(t.cx.remk(e, Lam(a, b))) }
        Let(a, v, b) => { let b = drop_arg(t, b, j)?; return Some(t.cx.remk(e, Let(a, v, b))) }
        _ => {}
    }
    deep();
    let (f, mut xs) = t.cx.spine(e);
    let Const(c, ls) = t.cx.n(f) else { return None };
    if show(c) == "Eq.ndrec" && xs.len() >= 6 {
        let k = xs.len() - 6 + j;
        xs[2] = drop_pi(t, xs[2], 1, k)?;
        xs[3] = drop_arg(t, xs[3], k)?;
        return Some(t.cx.apps(f, &xs));
    }
    let r = rule(c);
    if let Some(how @ (R::Cases | R::Rec | R::RecOn)) = r {
        let mut cs = Cases::of(t, c, ls, how, &xs)?;
        if cs.inductive() { return None }
        let k = cs.extra.len() + j;
        cs.motive = drop_pi(t, cs.motive, cs.idx.len() + 1, k)?;
        for i in 0..cs.minors.len() { cs.minors[i] = drop_arg(t, cs.minors[i], cs.fields(i) + k)? }
        return Some(cs.term(t));
    }
    // the result type is a parameter; the types of later parameters may name it only as their result
    let (mut ty, mut doms) = (t.cx.const_type(c, ls), vec![]);
    while let Pi(a, b) = t.cx.n(ty) { doms.push(a); ty = b }
    let n = doms.len();
    if xs.len() < n { return None }
    let p = if let Var(v) = t.cx.n(ty) { n - 1 - v as usize } else if r == Some(R::NoConf) && xs.len() == n {
        let ys = t.cx.spine(ty).1;
        let heads: Vec<Option<Name>> = ys.iter().rev().filter_map(|&y| if let Var(v) = t.cx.n(y) { Some(t.cx.head_const(xs[n - 1 - v as usize]).filter(|&k| matches!(decl(k).kind, Kind::Ctor { .. }))) } else { None }).collect();
        let cons: Vec<Name> = heads.into_iter().flatten().collect();
        if cons.len() != 2 || cons[0] == cons[1] { return None }
        (0..n).find(|&i| matches!(t.cx.n(doms[i]), Sort(_)) && show(env().binders(decl(c).ty)[i].0) == "P")?
    } else { return None };
    let k = xs.len() - n + j;
    xs[p] = drop_pi(t, xs[p], 0, k)?;
    for i in p + 1..n {
        let v = (i - 1 - p) as u32;
        if !loose_has(t, doms[i], v) { continue }
        let (mut a, mut m) = (doms[i], 0);
        while let Pi(d, b) = t.cx.n(a) { if loose_has(t, d, v + m) { return None } a = b; m += 1 }
        if t.cx.n(a) != Var(v + m) { return None }
        xs[i] = drop_arg(t, xs[i], m as usize + k)?;
    }
    Some(t.cx.apps(f, &xs))
}
fn is_refl(t: &Tr, e: E) -> bool { t.cx.is(e, "Eq.refl") || t.cx.is(e, "rfl") }
/// T.casesOn (fun x' => x = x' → G) x (fun fields h => Eq.ndrec m h.symm …) rfl, as the case analysis with the motive of the casts.
fn direct(t: &mut Tr, c: &Cases) -> Option<Cases> {
    if !c.idx.is_empty() || c.inductive() { return None }
    let ms: Vec<(E, usize)> = c.minors.iter().enumerate().map(|(k, &m)| (m, c.fields(k))).collect();
    let (motive, minors, extra) = uncast(t, c.major, &ms, &c.extra)?;
    Some(Cases { motive, minors, extra, ..c.clone() })
}
fn uncast(t: &mut Tr, major: E, minors: &[(E, usize)], extra: &[E]) -> Option<(E, Vec<E>, Vec<E>)> {
    if !is_refl(t, *extra.first()?) || !matches!(t.cx.n(major), Local(..)) { return None }
    let (mut common, mut r): (Option<(E, Vec<E>)>, Vec<E>) = (None, vec![]);
    for &(m, n) in minors {
        let b = under(t, m, n + 1)?;
        let (f, xs) = t.cx.spine(b);
        if !t.cx.is(f, "Eq.ndrec") || xs.len() < 6 || xs[4] != major || loose_has(t, xs[3], 0) || t.cx.loose(xs[2]) > 0 || xs[6..].iter().any(|&x| t.cx.loose(x) > 0) { return None }
        let here = (xs[2], xs[6..].to_vec());
        if common.get_or_insert(here.clone()) != &here { return None }
        let mut nodes = vec![m];
        for _ in 0..n { let Lam(_, b) = t.cx.n(*nodes.last().unwrap()) else { unreachable!() }; nodes.push(b) }
        let mut b = lower(t, xs[3], 0);
        for &y in nodes[..n].iter().rev() { let Lam(a, _) = t.cx.n(y) else { unreachable!() }; b = t.cx.remk(y, Lam(a, b)) }
        r.push(b);
    }
    let (m, more) = common?;
    Some((m, r, [&more[..], &extra[1..]].concat()))
}
/// The same for a lemma that is a case analysis, as WithTop.recTopCoe.
fn direct_lemma(t: &mut Tr, c: Name, ls: Ls, xs: &[E]) -> Option<E> {
    let n = env().binders(decl(c).ty).len();
    if xs.len() <= n || !is_refl(t, xs[n]) { return None }
    let (mut ty, mut doms) = (t.cx.const_type(c, ls), vec![]);
    while let Pi(a, b) = t.cx.n(ty) { doms.push(a); ty = b }
    let App(f, x) = t.cx.n(ty) else { return None };
    let (Var(m), Var(x)) = (t.cx.n(f), t.cx.n(x)) else { return None };
    let (m, x) = (n - 1 - m as usize, n - 1 - x as usize);
    let mut at = vec![];
    for i in m + 1..n {
        let v = (i - 1 - m) as u32;
        if !loose_has(t, doms[i], v) { continue }
        let (mut a, mut k) = (doms[i], 0);
        while let Pi(d, b) = t.cx.n(a) { if loose_has(t, d, v + k) { return None } a = b; k += 1 }
        if t.cx.n(t.cx.head(a)) != Var(v + k) { return None }
        at.push((i, k as usize));
    }
    let ms: Vec<(E, usize)> = at.iter().map(|&(i, k)| (xs[i], k)).collect();
    let (motive, minors, extra) = uncast(t, xs[x], &ms, &xs[n..])?;
    let mut ys = xs[..n].to_vec();
    ys[m] = motive;
    for (&(i, _), y) in at.iter().zip(minors) { ys[i] = y }
    let f = t.cx.mk(Const(c, ls));
    Some(t.cx.apps(f, &[ys, extra].concat()))
}
/// A local for the next binder of a minor premise; the name is the premise's, else the node's.
pub fn field(t: &mut Tr, minor: &mut E, node: E, ty: E, tag: u32, es: &mut Vec<E>) -> E {
    let named = if let Lam(_, b) = t.cx.n(*minor) { std::mem::replace(minor, b) } else { node };
    let x = t.fresh(named, ty, tag, es);
    es.push(x);
    x
}
/// let (a, b) = h in body
fn split(t: &mut Tr, h: A, xs: &[E], body: A) -> A {
    let vs: Vec<V> = xs.iter().map(|&x| t.v(x, false)).collect();
    let inferred = t.l.o.inferable(body);
    let b = t.l.o.lams(&vs, body);
    t.l.o.raw(if inferred { "isplit $, $.." } else { "csplit $, $.." }, &[h, b])
}
/// What follows from the equation h : q between constructors. Those of a sealed ℤ are no constructors to cc.
fn apart(t: &mut Tr, h: A, q: E) -> A {
    let ty = t.cx.spine(q).1[0];
    if env().shut_rec.is_some_and(|c| crate::base::row(c, "linear").is_some()) && t.cx.quiet(|c| { let w = c.whnf(ty); c.is(w, "Int") }) { let xs = [g(t, "omega"), g(t, "Int-linear"), h]; return t.l.o.raw("c$g only ($g, $,)", &xs) }
    let f = g(t, "cc");
    t.l.o.raw(CC, &[f, h])
}
fn typed(t: &mut Tr, h: A, s: Sh, p: E) -> A { t.named_term(h, s, p, |_, h| h) }
/// The proof e in a shape that 'want' accepts, else in the shape 'or' at w.
fn scrutinee(t: &mut Tr, e: E, w: E, want: fn(Shape) -> bool, or: Shape) -> (A, Sh, E) {
    let Some((h, s, p)) = attempt(|| t.infer(e)).map_err(|f| if matches!(f.kind, "deep" | "steps" | "too-large" | "hard-data") { std::panic::resume_unwind(Box::new(f)) }).ok().filter(|x| t.has_shape(x.1, x.2)) else {
        let deep = t.shape_of(w, Style::Native, false);
        let h = t.check(e, w, deep);
        return (typed(t, h, deep, w), deep, w);
    };
    if want(t.shape(s)) { return (h, s, t.view(p)) }
    if let Some(r) = unfold_at(t, h, s, p, want) { return r }
    let deep = t.shape_of(w, Style::Native, false);
    let s2 = match t.shape(deep) { Shape::Ex(b) if matches!(t.shape(b), Shape::And(..) | Shape::Ex(..)) && !has_iff(t, b) && t.enc_inst(deep, w).is_some_and(|i| codes_ok(t, i)) && t.site(w, "dec").is_some() => deep, _ => t.sh(or) };
    let h = t.coerce(h, s, p, s2, w);
    (typed(t, h, s2, w), s2, w)
}
fn cases(t: &mut Tr, e: E, mut c: Cases, p: E, s: Sh) -> Option<A> {
    let (mut changed, k) = (false, t.known.clone());
    if let Some(d) = direct(t, &c) { c = d; changed = true }
    if let Some(b) = iota(t, &c) { return Some(t.check(b, p, s)) }
    if !c.inductive() {
        changed |= inward(t, &mut c);
        let mut ms: Vec<(E, usize)> = c.minors.iter().enumerate().map(|(i, &m)| (m, c.fields(i))).collect();
        changed |= prune(t, &mut c.motive, c.idx.len() + 1, &mut ms, &mut c.extra);
        c.minors = ms.iter().map(|m| m.0).collect();
    }
    let (w, d) = (c.major_type(t), ind(c.ind).unwrap());
    let prop = t.cx.is_prop(w);
    let again = |t: &mut Tr, c: &Cases| changed.then(|| { let e = c.term(t); t.check(e, p, s) });
    let mut es = vec![e, p];
    let mut m = c.minors.first().copied().unwrap_or(e);
    let go = |t: &mut Tr, k: usize, xs: &[E]| { let b = t.cx.beta(c.minors[k], &[xs, &c.extra].concat()); let b = simplify(t, b); t.check(b, p, s) };
    if c.ind == k.eq {
        if c.how == R::Rec { return again(t, &c) }
        let f = t.cx.mk(Const(named("Eq.rec"), c.ls));
        let r = t.cx.apps(f, &[&c.ps[..], &[c.motive, c.minors[0], c.idx[0], c.major], &c.extra].concat());
        return Some(t.check(r, p, s));
    }
    if c.ind == k.and || c.ind == k.iff {
        let and = c.ind == k.and;
        let (h, s1, q) = if and { scrutinee(t, c.major, w, |s| matches!(s, Shape::And(..)), Shape::And(EL, EL)) } else { scrutinee(t, c.major, w, |s| matches!(s, Shape::Iff(..)), Shape::Iff(EL, EL)) };
        let (Shape::And(a, b) | Shape::Iff(a, b)) = t.shape(s1) else { unreachable!() };
        let ys = t.cx.spine(q).1;
        let parts = if and { [(ys[0], a), (ys[1], b)] } else { [(t.cx.mk(Pi(ys[0], ys[1])), t.sh(Shape::Pi(Some(a), b))), (t.cx.mk(Pi(ys[1], ys[0])), t.sh(Shape::Pi(Some(b), a)))] };
        es.push(q);
        let xs = parts.map(|(y, a)| field(t, &mut m, u32::MAX, y, proof_tag(a), &mut es));
        let b = go(t, 0, &xs);
        return Some(split(t, h, &xs, b));
    }
    if c.ind == k.fals {
        let (no, q) = (t.sh(Shape::False), t.cx.konst(k.fals, &[]));
        let h = t.check(c.major, q, no);
        if s == no || matches!(t.l.o.n(bare(t, h)), AN::Raw(r, _) if t.l.o.text(r) == CC) { return Some(h) }
        let (ty, l) = (t.form_ty(s, p), t.form_lev(s, p));
        let f = t.l.o.global("absurd", &l);
        let f = t.l.o.named(f, Mode::Implicit, "A", ty);
        return Some(t.l.o.app(f, h));
    }
    let nonempty = show(c.ind) == "Nonempty";
    if c.ind == k.exists || c.ind == k.or || nonempty {
        let key = t.site(e, "obtain")?;
        if c.ind == k.or && (t.cx.is(c.major, "Classical.em") || t.cx.is(c.major, "Decidable.em") || t.cx.is(c.major, "em")) {
            let r = by_cases(t, e, c.ps[0], c.minors[0], c.minors[1], &c.extra, p, s)?;
            return Some(t.mark(key, r));
        }
        let (goal, mm) = (t.form_ty(s, p), mere(t, s, p)?);
        let r = if nonempty {
            let (h, tag, ty) = (t.check(c.major, w, EL), t.first_tag(c.ps[0]), t.ty(c.ps[0]));
            let x = field(t, &mut m, u32::MAX, c.ps[0], tag, &mut es);
            let (b, v) = (go(t, 0, &[x]), t.v(x, false));
            let (b, f) = (t.l.o.lam(v, b), imps(t, "nonempty_elim", &[("α", ty), ("C", goal)]));
            let f = inst(t, f, "m", mm);
            t.l.o.apps(f, &[h, b])
        } else if c.ind == k.exists {
            let (h, s1, q) = scrutinee(t, c.major, w, |s| matches!(s, Shape::Ex(..)), Shape::Ex(EL));
            let (Shape::Ex(b), ys) = (t.shape(s1), t.cx.spine(q).1) else { unreachable!() };
            es.push(q);
            let tag = t.first_tag(ys[0]);
            let x = field(t, &mut m, ys[1], ys[0], tag, &mut es);
            let px = t.cx.beta(ys[1], &[x]);
            let hx = field(t, &mut m, u32::MAX, px, proof_tag(b), &mut es);
            let (body, ty, fam, vs) = (go(t, 0, &[x, hx]), t.ty(ys[0]), t.form_ty(b, px), [t.v(x, false), t.v(hx, false)]);
            let (body, fam) = (t.l.o.lams(&vs, body), t.l.o.lam(vs[0], fam));
            let f = imps(t, "obtain", &[("α", ty), ("P", fam), ("C", goal)]);
            let f = inst(t, f, "m", mm);
            obtain_more(t, ty, vs, h, body).unwrap_or_else(|| t.l.o.apps(f, &[h, body]))
        } else {
            let (h, s1, q) = scrutinee(t, c.major, w, |s| matches!(s, Shape::Or(..)), Shape::Or(EL, EL));
            let (Shape::Or(a, b), ys) = (t.shape(s1), t.cx.spine(q).1) else { unreachable!() };
            es.push(q);
            let fs = [(0, a), (1, b)].map(|(i, a)| { let mut m = c.minors[i]; let x = field(t, &mut m, u32::MAX, ys[i], proof_tag(a), &mut es.clone()); let (b, v) = (go(t, i, &[x]), t.v(x, false)); eta(t, v, b) });
            let ts = [t.form_ty(a, ys[0]), t.form_ty(b, ys[1])];
            let f = imps(t, "or_elim", &[("A", ts[0]), ("B", ts[1]), ("C", goal)]);
            let f = inst(t, f, "m", mm);
            t.l.o.apps(f, &[h, fs[0], fs[1]])
        };
        return Some(t.mark(key, r));
    }
    if d.structure_like() {
        let n = c.fields(0);
        if n == 0 { return Some(go(t, 0, &[])) }
        let proj = |t: &mut Tr, x: E| (0..n).map(|i| t.cx.mk(Proj(c.ind, i as u32, x))).collect::<Vec<E>>();
        if !prop {
            let (ils, xs) = (c.levels(t), proj(t, c.major));
            let (u, sig) = (t.use_sig(c.ind, ils).0, t.use_sig(d.ctors[0], ils).1);
            // a pair, with the names of its parts
            if n == 2 && matches!(t.cx.n(c.major), Local(..) | LetLocal(..)) && under(t, m, 2).is_some() && crate::base::field_label(u.item, 0) == "0" && crate::base::field_label(u.item, 1) == "1" && t.site(e, "pair").is_some() {
                let mut ty = t.cx.const_type(d.ctors[0], ils);
                for _ in &c.ps { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
                let (mut ty, mut ys) = (t.cx.inst(ty, &c.ps), vec![]);
                for i in 0..2 {
                    let (Pi(a, b), l) = (t.cx.n(ty), t.cx.above(&es)) else { return None };
                    let y = match sig.params[c.ps.len() + i].kind { PK::Proof(h) => t.cx.local(l, a, proof_tag(h)), _ => t.cx.let_local(l, a, xs[i], DATA) };
                    if let Some(&(name, _)) = t.cx.binder.get(&m) { t.l.hints.entry(y).or_insert(name); }
                    let Lam(_, r) = t.cx.n(m) else { unreachable!() };
                    m = r;
                    es.push(y); ys.push(y);
                    ty = t.cx.inst(b, &[y]);
                }
                let (b, h) = (go(t, 0, &ys), t.val(c.major));
                return Some(split(t, h, &ys, b));
            }
            if crate::base::made(c.ind).is_some() && !t.l.dec.sure { let k = t.site(e, "made")?; let r = go(t, 0, &xs); return Some(t.mark(k, r)) }
            return Some(go(t, 0, &xs));
        }
        for i in 0..n { let f = t.cx.field_type(w, i as u32, c.major); if !t.cx.is_prop(f) { return again(t, &c) } }
        let rec = t.shape_of(w, Style::Native, false);
        if matches!(t.cx.n(c.major), Local(_, u, tag) if tag == proof_tag(rec) && t.cx.head_const(u) == Some(c.ind)) { let xs = proj(t, c.major); return Some(go(t, 0, &xs)) }
        let (h, s1, q) = t.infer(c.major);
        let h = t.coerce(h, s1, q, rec, w);
        let x = t.fresh(u32::MAX, w, proof_tag(rec), &es);
        let xs = proj(t, x);
        let (b, v) = (go(t, 0, &xs), t.v(x, false));
        let ty = if t.l.o.inferable(h) { g(t, "_") } else { t.form_ty(rec, w) };
        return Some(t.l.o.mk(AN::Let(v, ty, h, b)));
    }
    if show(c.ind) == "Nat.le" && !t.l.dec.sure { if let Some(b) = never_le(t, &c, p) { return Some(t.check(b, p, s)) } }
    if show(c.ind) == "List.Mem" && c.how == R::Cases && !t.l.dec.sure { if let Some(k) = t.site(e, "members") { let whole = c.term(t); match members_of(t, whole, &c) {
        Some(Ok(b)) => { let b = simplify(t, b); let r = t.check(b, p, s); return Some(t.mark(k, r)) }
        Some(Err((m, at, more))) => {
            let Lam(a, b) = t.cx.n(m) else { return None };
            let all = t.cx.remk(m, Pi(a, b));
            let sh = t.shape_of(all, Style::Native, false);
            let Shape::Pi(_, rest) = t.shape(sh) else { return None };
            let r = fin_cases(t, m, rest, &at)?;
            let r = typed(t, r, sh, all);
            let (r, s1, q) = t.apply_proof(r, sh, all, &[&c.ps[1..2], &more[..]].concat());
            let r = t.coerce(r, s1, q, s, p);
            return Some(t.mark(k, r));
        }
        None => {}
    } } }
    if prop {
        if crate::ind::by_family(c.ind) && c.how == R::Cases && !t.l.dec.sure && c.extra.first().is_some_and(|&x| is_refl(t, x)) && { let l = c.levels(t); !t.use_sig(c.ind, l).0.uniform } { let whole = c.term(t); if let Some(r) = attempt(|| crate::dec_cases::helper(t, whole, &c, p, s)).ok().flatten() { return Some(r) } }
        if crate::ind::by_family(c.ind) && level::item_mask(t.l.item).0 != c.c { if let Some(key) = t.site(e, "elim") { if let Some(r) = elim(t, e, &c, w, p, s) { return Some(t.mark(key, r)) } } }
        return again(t, &c);
    }
    if show(c.ind) == "Decidable" && c.constant(t).is_some() {
        if let Some(key) = t.site(e, "obtain") { if let Some(r) = by_cases(t, e, c.ps[0], c.minors[1], c.minors[0], &c.extra, p, s) { return Some(t.mark(key, r)) } }
    }
    if c.how == R::Cases && !t.l.dec.sure { let whole = c.term(t); if let Some(r) = attempt(|| crate::dec_cases::helper(t, whole, &c, p, s)).ok().flatten() { return Some(r) } }
    if !t.l.dec.sure { if let Some(b) = unboxed(t, &c) { if let Some(k) = t.site(e, "unboxed") { let b = simplify(t, b); if let Ok(r) = attempt(|| t.check(b, p, s)) { return Some(t.mark(k, r)) } } } }
    if d.nested == 0 { if let Some(key) = t.site(e, "elim") { if let Some(r) = elim(t, e, &c, w, p, s) { return Some(t.mark(key, r)) } } }
    again(t, &c)
}
/// obtain h λ a k. obtain k λ b …  as obtain₂ h λ a b …
fn obtain_more(t: &mut Tr, ty: A, [x, k]: [V; 2], h: A, body: A) -> Option<A> {
    let (AN::Lam(_, b), AN::Lam(..)) = (t.l.o.n(body), t.l.o.n(body)) else { return None };
    let AN::Lam(_, b) = t.l.o.n(b) else { return None };
    let AN::App(f, rest) = t.l.o.n(bare(t, b)) else { return None };
    let AN::App(mut f, y) = t.l.o.n(f) else { return None };
    if t.l.o.n(y) != AN::Var(k) || free(t, rest, k) { return None }
    let mut ys = vec![];
    while let AN::Named(g, _, _, y) = t.l.o.n(f) { ys.push(y); f = g }
    let name = if is_global(t, f, "obtain") { "obtain₂" } else if is_global(t, f, "obtain₂") { "obtain₃" } else { return None };
    ys.reverse();
    let n = ys.len();
    if ys.iter().any(|&y| free(t, y, k)) || free(t, ys[n - 2], x) { return None }
    let mut r = vec![("{α", ty)];
    for i in 0..n - 2 { r.push((if i == n - 3 { "{P" } else { ["{β", "{γ"][i] }, t.l.o.lam(x, ys[i]))) }
    r.extend([("{C", ys[n - 2]), ("⦃m", ys[n - 1]), ("", h), ("", t.l.o.lam(x, rest))]);
    Some(t.at(name, "", &r))
}
/// ∣ (a, ∣ (b, h) ∣₁) ∣₁ as witness₂ a b h
fn witness_more(t: &mut Tr, [x, h]: [A; 2]) -> Option<A> {
    let AN::Raw(s, l) = t.l.o.n(h) else { return None };
    let (s, l) = (t.l.o.text(s).to_string(), t.l.o.lists[l as usize].clone());
    let (name, rest) = match &*s { "c∣ $ ∣₁" => { let AN::Tuple(ys) = t.l.o.n(l[0]) else { return None }; ("witness₂", t.l.o.lists[ys as usize].clone()) } "c$g $ $ $" if is_global(t, l[0], "witness₂") => ("witness₃", l[1..].to_vec()), _ => return None };
    let f = g(t, name);
    Some(t.l.o.raw(&format!("c$g{}", " $".repeat(rest.len() + 1)), &[&[f, x], &rest[..]].concat()))
}
fn by_cases(t: &mut Tr, e: E, q: E, yes: E, no: E, extra: &[E], p: E, s: Sh) -> Option<A> {
    let sq = t.shape_of(q, Style::Native, false);
    let (m, not, nq) = (mere(t, sq, q)?, t.sh(Shape::Not(sq)), t.cx.call("Not", &[], &[q]));
    let fs = [(yes, q, sq), (no, nq, not)].map(|(f, q, sq)| {
        let mut m = f;
        let x = field(t, &mut m, u32::MAX, q, proof_tag(sq), &mut vec![e, p]);
        let b = t.cx.beta(f, &[&[x], extra].concat());
        let (b, v) = (t.check(b, p, s), t.v(x, false));
        eta(t, v, b)
    });
    let (f, ty, goal) = (g(t, "by_em"), t.form_ty(sq, q), t.form_ty(s, p));
    let f = t.l.o.app(f, ty);
    let f = t.l.o.named(f, Mode::Implicit, "C", goal);
    let f = inst(t, f, "m", m);
    Some(t.l.o.apps(f, &fs))
}

/// λ v. b, contracted.
fn eta(t: &mut Tr, v: V, b: A) -> A {
    if let AN::Mark(k, x) = t.l.o.n(b) { let r = eta(t, v, x); return if let AN::Lam(..) = t.l.o.n(r) { t.l.o.lam(v, b) } else { t.l.o.mk(AN::Mark(k, r)) } }
    if let AN::App(f, x) = t.l.o.n(b) { if t.l.o.n(x) == AN::Var(v) && !free(t, f, v) { return f } }
    t.l.o.lam(v, b)
}
/// The shape s suits a proposition whose native shape is n.
pub fn suits(t: &mut Tr, s: Sh, n: Sh) -> bool {
    if s == EL || s == n { return true }
    match (t.shape(s), t.shape(n)) {
        (Shape::Pi(d, c), Shape::Pi(d2, c2)) => (match (d, d2) { (Some(d), Some(d2)) => suits(t, d, d2), (None, None) => true, _ => false }) && suits(t, c, c2),
        (Shape::And(a, b), Shape::And(c, d)) | (Shape::Iff(a, b), Shape::Iff(c, d)) | (Shape::Or(a, b), Shape::Or(c, d)) => suits(t, a, c) && suits(t, b, d),
        (Shape::Not(a), Shape::Not(b)) | (Shape::Ex(a), Shape::Ex(b)) => suits(t, a, b),
        _ => false,
    }
}
/// Locals for the n binders of the family f of type ty, and the body.
pub fn open_family(t: &mut Tr, f: E, mut ty: E, n: usize, es: &[E]) -> (Vec<E>, E) {
    let (mut xs, mut b, mut es) = (vec![], f, es.to_vec());
    es.push(f);
    for _ in 0..n {
        let Pi(d, r) = t.cx.n(ty) else { crate::fail!("dec", "no family") };
        let (named, d) = if let Lam(d2, _) = t.cx.n(b) { (b, d2) } else { (ty, d) };
        let tag = t.first_tag(d);
        let x = t.fresh(named, d, tag, &es);
        es.push(x); xs.push(x);
        ty = t.cx.inst(r, &[x]);
        b = t.cx.beta(b, &[x]);
    }
    (xs, b)
}
fn elim(t: &mut Tr, e: E, c: &Cases, w: E, p: E, s: Sh) -> Option<A> {
    let (d, ils, np) = (ind(c.ind).unwrap(), c.levels(t), c.ps.len());
    let mut names = vec![];
    for &k in &d.ctors {
        let (u, _) = t.use_sig(k, ils);
        names.push(match crate::base::row(u.item, "main") { Some(r) => if r.open == "con" || r.antt.starts_with("Int-") && env().shut_rec.is_none() { r.antt.clone() } else { return None }, None => t.name(u.item, "con") });
    }
    let mut ty = t.cx.const_type(c.c, c.ls);
    for _ in 0..np { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
    let ty = t.cx.inst(ty, &c.ps);
    let Pi(mt, rest) = t.cx.n(ty) else { return None };
    let plain = c.idx.is_empty() && c.constant(t).is_some() && (c.extra.is_empty() || !c.inductive());
    let (ys, body) = open_family(t, c.motive, mt, c.idx.len() + 1, &[e, p]);
    let native = t.shape_of(body, Style::Native, false);
    let sm = if plain { s } else if c.extra.is_empty() && s != EL && suits(t, s, native) { s } else { native };
    let motive = if plain && c.inductive() { lams(t, &ys, p) } else { c.motive };
    let base = t.cx.above(&[e, p]);
    let m = t.cx.local(base, mt, 0);
    let mut r = t.cx.inst(rest, &[m]);
    if c.how != R::Rec { for &x in c.idx.iter().chain([&c.major]) { let Pi(_, b) = t.cx.n(r) else { return None }; r = t.cx.inst(b, &[x]) } }
    // a predicate goes by its family: a recursive premise is a member of it, and close makes the proof
    let family = if crate::ind::by_family(c.ind) { let u = t.use_sig(c.ind, ils).0; if u.uniform { return None } Some(crate::ind::family_tags(t, u.item)?) } else { None };
    let part = |t: &mut Tr, name: &'static str, w: E, more: &str| { let (u, s) = t.use_sig(c.ind, ils); let (n, ty, xs) = (t.name(u.item, name), t.cx.const_type(c.ind, ils), t.cx.spine(w).1);
        let g = t.l.o.global(&n, &[&u.alevels[..], more].iter().filter(|x| !x.is_empty()).copied().collect::<Vec<_>>().join(", ")); t.telescope(g, ty, &s, &s.takes, &xs, true).0 };
    let closed = |t: &mut Tr, x: E, a: A| { let w = t.cx.local_type(x); let w = if t.cx.head_const(w) == Some(c.ind) { w } else { t.cx.whnf(w) }; let (f, v) = (part(t, "close", w, ""), t.v(x, false)); let y = t.l.o.var(v); let y = t.l.o.app(f, y); crate::ind::subst(&mut t.l.o, a, &[(v, y)].into_iter().collect()) };
    let mut cases = vec![];
    for (k, &con) in d.ctors.iter().enumerate() {
        let Pi(mut a, b) = t.cx.n(r) else { return None };
        r = t.cx.inst(b, &[c.minors[k]]);
        let (sig, n) = (t.use_sig(con, ils).1, c.fields(k));
        let (mut xs, mut es, mut minor, mut hyps) = (vec![], vec![e, p, m], c.minors[k], Map::default());
        while let Pi(dom, b) = t.cx.n(a) {
            let real = t.cx.subst(dom, &[m], &[motive]);
            let x = if xs.len() < n {
                let tag = if let Some(f) = &family { f[k][xs.len()].unwrap_or(proof_tag(EL)) } else if let PK::Proof(h) = sig.params[np + xs.len()].kind { proof_tag(h) } else { DATA };
                field(t, &mut minor, a, real, tag, &mut es)
            } else {
                let l = t.cx.above(&es);
                let (zs, end) = t.cx.open_pis(dom, l, usize::MAX);
                let mut sh = sm;
                for &z in zs.iter().rev() { let u = t.cx.local_type(z); let d = t.cx.is_prop(u).then_some(EL); sh = t.sh(Shape::Pi(d, sh)) }
                let of = t.cx.head(*t.cx.spine(end).1.last()?);
                let x = field(t, &mut minor, a, real, proof_tag(sh), &mut es);
                hyps.insert(of, x);
                x
            };
            xs.push(x);
            a = t.cx.inst(b, &[x]);
        }
        let b = t.cx.beta(c.minors[k], &[&xs[..], if plain { &c.extra } else { &[] }].concat());
        let b = simplify(t, b);
        let body = if plain { t.check(b, p, s) } else { let end = t.cx.subst(a, &[m], &[motive]); t.check(b, end, sm) };
        let mut body = body;
        if let Some(f) = &family { for i in 0..n { if f[k][i].is_none() { body = closed(t, xs[i], body) } } }
        let (mut vs, mut shape) = (vec![], String::new());
        for &x in &xs[..n] {
            vs.push(t.v(x, false));
            if let Some(&h) = hyps.get(&x) { vs.push(t.v(h, false)); shape.push_str("rh") } else { shape.push('x') }
        }
        let f = g(t, &names[k]);
        cases.push(t.l.o.case(f, &shape, &vs, body));
    }
    if family.is_some() {
        let q = if plain { p } else { t.cx.beta(c.motive, &[&c.idx[..], &[c.major]].concat()) };
        let (m, goal, l, h) = (mere(t, sm, q)?, t.form_ty(sm, q), t.form_lev(sm, q), t.check(c.major, w, EL));
        let v = t.l.o.new_var("d", 0);
        let x = t.l.o.var(v);
        let r = if plain { t.l.o.elim(x, &[], &cases) } else {
            let (f, vs) = (t.form_ty(sm, body), ys.iter().map(|&y| t.v(y, false)).collect::<Vec<_>>());
            let f = closed(t, *ys.last().unwrap(), f);
            let f = t.l.o.lams(&vs, f);
            t.l.o.elim(x, &[f], &cases)
        };
        let (f, r) = (part(t, "open", w, &l), t.l.o.lam(v, r));
        let f = t.l.o.named(f, Mode::Implicit, "Goal", goal);
        let f = inst(t, f, "mGoal", m);
        let r = t.l.o.apps(f, &[h, r]);
        if plain { return Some(r) }
        let (r, s1, q) = t.apply_proof(r, sm, q, &c.extra);
        return Some(t.coerce(r, s1, q, s, p));
    }
    let mut x = t.data_arg(c.major, w);
    if !t.l.o.inferable(x) { let u = t.ty(w); x = t.l.o.mk(AN::Ann(u, x)) }
    if plain { return Some(t.l.o.elim(x, &[], &cases)) }
    let (f, vs) = (t.form_ty(sm, body), ys.iter().map(|&y| t.v(y, false)).collect::<Vec<_>>());
    let f = t.l.o.lams(&vs, f);
    let r = t.l.o.elim(x, &[f], &cases);
    if c.idx.is_empty() && !d.reflexive && d.all.len() == 1 { t.l.dec.elim.simple_types.insert(r); }
    let q = t.cx.beta(c.motive, &[&c.idx[..], &[c.major]].concat());
    let (r, s1, q) = t.apply_proof(r, sm, q, &c.extra);
    Some(t.coerce(r, s1, q, s, p))
}
fn lam(t: &mut Tr, e: E, p: E, s: Sh) -> A {
    if let Some(r) = fold(t, e, p, s, |s| matches!(s, Shape::Pi(..) | Shape::Not(_))) { return r }
    if !t.l.dec.sure { if let Some(r) = attempt(|| inside(t, e, p, s)).ok().flatten() { return r } }
    let r = t.check_new(e, p, s);
    let AN::Lam(v, b) = t.l.o.n(r) else { return r };
    if let AN::Elim(x, ms, cs) = t.l.o.n(bare(t, b)) {
        let (ms, cs) = (t.l.o.lists[ms as usize].clone(), t.l.o.lists[cs as usize].clone());
        let one = ms.len() == 1 && matches!(t.l.o.n(ms[0]), AN::Lam(_, b) if !matches!(t.l.o.n(b), AN::Lam(..)));
        if t.l.o.n(x) == AN::Var(v) && (one || ms.is_empty()) && !cs.is_empty() && !t.l.o.variables(&[&ms[..], &cs].concat()).contains(&v) {
            let text = format!("celim [ {} ]", vec!["$,"; cs.len()].join(" | "));
            let f = t.l.o.raw(&text, &cs);
            return if let AN::Mark(k, _) = t.l.o.n(b) { t.l.o.mk(AN::Mark(k, f)) } else { f };
        }
    }
    eta(t, v, b)
}
/// Introductions, against a goal of any shape.
fn intro(t: &mut Tr, e: E, r: R, xs: &[E], p: E, s: Sh) -> Option<A> {
    let n = match r { R::TrueI => 0, R::OrI(_) => 3, _ => 4 };
    if xs.len() != n { return None }
    let k = t.known.clone();
    let head = match r { R::TrueI => k.tru, R::OrI(_) => k.or, R::AndI => k.and, R::IffI => k.iff, _ => k.exists };
    match (r, t.shape(s)) {
        (R::AndI, Shape::And(..)) | (R::IffI, Shape::Iff(..)) => return None,
        (R::TrueI, Shape::True) => return Some(t.base("tt", "0", &[])),
        (R::ExI, Shape::Ex(b)) => {
            let ys = t.cx.spine(p).1;
            let q = t.cx.beta(ys[1], &[xs[2]]);
            let r = [t.first_arg(xs[2], ys[0]), t.check(xs[3], q, b)];
            if let Some(w) = witness_more(t, r) { return Some(w) }
            let r = t.l.o.tuple(&r);
            return Some(t.l.o.raw("c∣ $ ∣₁", &[r]));
        }
        (R::OrI(left), Shape::Or(a, b)) => {
            let ys = t.cx.spine(p).1;
            let (h, ts) = (if left { t.check(xs[2], ys[0], a) } else { t.check(xs[2], ys[1], b) }, [t.form_ty(a, ys[0]), t.form_ty(b, ys[1])]);
            let f = imps(t, if left { "or_inl" } else { "or_inr" }, &[("A", ts[0]), ("B", ts[1])]);
            return Some(t.l.o.app(f, h));
        }
        _ => {}
    }
    let w = t.cx.infer(e);
    let (f, ys) = t.cx.spine(w);
    if t.cx.head_const(f) != Some(head) { return None }
    let h = match r {
        R::TrueI => g(t, "in_true"),
        R::ExI => {
            let (l, a, pr) = t.ex_parts(&ys);
            let q = t.cx.beta(ys[1], &[xs[2]]);
            let r = [t.first_arg(xs[2], ys[0]), t.check(xs[3], q, EL)];
            let f = t.l.o.global("in_ex", &l);
            let f = t.l.o.named(f, Mode::Implicit, "α", a);
            let f = t.l.o.named(f, Mode::Implicit, "p", pr);
            t.l.o.apps(f, &r)
        }
        _ => {
            let (u, v) = (t.val(ys[0]), t.val(ys[1]));
            let (name, r) = match r {
                R::OrI(left) => (if left { "in_left" } else { "in_right" }, vec![t.check(xs[2], ys[!left as usize], EL)]),
                R::AndI => ("in_and", vec![t.check(xs[2], ys[0], EL), t.check(xs[3], ys[1], EL)]),
                _ => { let sh = t.sh(Shape::Pi(Some(EL), EL)); ("in_iff", [0, 1].map(|i| { let q = t.cx.mk(Pi(ys[i], ys[1 - i])); t.check(xs[2 + i], q, sh) }).to_vec()) }
            };
            let f = imps(t, name, &[("p", u), ("q", v)]);
            t.l.o.apps(f, &r)
        }
    };
    Some(t.coerce(h, EL, w, s, p))
}
pub fn inline(t: &mut Tr, c: Name, ls: Ls, xs: &[E], r: R) -> Option<E> {
    let bs = env().binders(decl(c).ty);
    if r == R::Aux {
        let own = show(level::item_const(t.l.item).0);
        let Kind::Thm(v) = decl(c).kind else { return None };
        if t.l.sites.frozen || crate::dec_arith::solver_made(c) || env().size(v) > if show(c).rsplit_once('.')?.0.ends_with(own) { 200_000 } else { 1500 } { return None }
    }
    let least = if decl(c).matcher { bs.len() } else { bs.iter().rposition(|b| b.1 != Bi::Explicit).map_or(0, |k| k + 1) };
    if xs.len() < least { return None }
    let v = t.cx.const_value(c, ls)?;
    if decl(c).matcher { rename(t, v, &mut vec![], bs.len(), xs, &mut Set::default()) }
    let b = t.cx.beta(v, xs);
    Some(simplify(t, b))
}
fn only_checked(t: &mut Tr, e: E, c: Name, ls: Ls, r: R, xs: &[E], p: E, s: Sh) -> Option<A> {
    match r {
        R::Cases | R::RecOn | R::Rec => { let cs = Cases::of(t, c, ls, r, xs)?; cases(t, e, cs, p, s) }
        R::Brec => brec(t, e, c, ls, xs, p, s),
        R::Dite | R::ByCases => {
            let (q, k) = if r == R::Dite { (*xs.get(1)?, 3) } else { (*xs.first()?, if show(c).starts_with('D') { 3 } else { 2 }) };
            if xs.len() < k + 2 { return None }
            let key = t.site(e, "obtain")?;
            let a = by_cases(t, e, q, xs[k], xs[k + 1], &xs[k + 2..], p, s)?;
            Some(t.mark(key, a))
        }
        R::AndI | R::IffI | R::ExI | R::OrI(_) | R::TrueI => fold(t, e, p, s, |s| matches!((r, s), (R::AndI, Shape::And(..)) | (R::IffI, Shape::Iff(..)) | (R::ExI, Shape::Ex(_)) | (R::OrI(_), Shape::Or(..)))).or_else(|| intro(t, e, r, xs, p, s)),
        R::Twin(_) => fold(t, e, p, s, |_| true),
        R::NoConf if show(c).rsplit_once('.').and_then(|x| find(x.0)).is_some_and(|k| matches!(decl(k).kind, Kind::Ctor { .. })) => {
            let n = env().binders(decl(c).ty).len();
            if xs.len() < n { return None }
            let key = t.site(e, "cc")?;
            let mut ty = t.cx.const_type(c, ls);
            for _ in 0..n - 2 { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
            let ty = t.cx.inst(ty, &xs[..n - 2]);
            let Pi(q, r) = t.cx.n(ty) else { return None };
            let r = t.cx.inst(r, &[xs[n - 2]]);
            let Pi(mut k, _) = t.cx.n(r) else { return None };
            let (path, mut es, mut m, mut ys, mut args) = (t.sh(Shape::Path), vec![e, p], xs[n - 1], vec![], vec![]);
            while let Pi(a, b) = t.cx.n(k) {
                let (f, zs) = t.cx.spine(a);
                let Const(_, l) = t.cx.n(f) else { break };
                let (l, het) = (t.cx.ls(l), t.cx.is(f, "HEq"));
                if !(het && t.soft(zs[0], zs[2]) || t.cx.is(f, "Eq")) { if t.cx.loose(b) > 0 || het { return None } break }
                let eq = t.cx.call("Eq", &l, &[zs[0], zs[1], zs[zs.len() - 1]]);
                let y = field(t, &mut m, k, eq, proof_tag(path), &mut es);
                ys.push((y, eq));
                args.push(if het { t.cx.call("heq_of_eq", &l, &[zs[0], zs[1], zs[3], y]) } else { y });
                k = b;
                if k == xs[env().binders(decl(c).ty).iter().position(|b| show(b.0) == "P")?] { break }
            }
            let b = t.cx.beta(xs[n - 1], &[&args[..], &xs[n..]].concat());
            let b = simplify(t, b);
            let (mut a, h) = (t.check(b, p, s), t.check(xs[n - 2], q, path));
            let h = typed(t, h, path, q);
            let by = apart(t, h, q);
            let by = t.mark(key, by);
            for &(y, eq) in ys.iter().rev() {
                let v = t.v(y, false);
                if !free(t, a, v) { continue }
                let (zs, ws) = (t.cx.spine(eq).1, t.cx.spine(q).1);
                let (con, us) = t.cx.spine(ws[1]);
                let field = match t.cx.head_const(con).map(|k| &decl(k).kind) { Some(&Kind::Ctor { ind: i, params, .. }) if ind(i)?.structure_like() => us[params..].iter().position(|&u| u == zs[1]).map(|k| (i, k)), _ => None };
                let by = match field {
                    Some((i, k)) => {
                        let (x, l) = (t.cx.mk(Var(0)), [t.cx.sort_of(ws[0]), t.cx.sort_of(zs[0])]);
                        let x = t.cx.mk(Proj(i, k as u32, x));
                        let f = t.cx.mk(Lam(ws[0], x));
                        let e = t.cx.call("congrArg", &l, &[ws[0], zs[0], ws[1], ws[2], f, xs[n - 2]]);
                        if t.cx.field_type(ws[0], k as u32, ws[1]) != t.cx.field_type(ws[0], k as u32, ws[2]) { return None }
                        t.check(e, eq, path)
                    }
                    None => by,
                };
                if t.l.o.n(a) == AN::Var(v) { a = by } else { let ty = t.form_ty(path, eq); a = t.l.o.mk(AN::Let(v, ty, by, a)) }
            }
            Some(a)
        }
        R::NoNat | R::NoConf => {
            let h = *xs.last()?;
            if r == R::NoNat && (xs.len() != 5 || t.shape(s) != Shape::False) { return None }
            let q = t.cx.quiet(|c| { let q = c.infer(h); c.whnf(q) });
            let (f, ys) = t.cx.spine(q);
            if t.cx.head_const(f) != Some(t.known.eq) { return None }
            let key = t.site(e, "cc")?;
            let [a, b] = [1, 2].map(|i| { let x = t.cx.whnf(ys[i]); match t.cx.n(x) { Nat(n) => Some(if t.cx.nats[n as usize].to_string() == "0" { u32::MAX } else { u32::MAX - 1 }), _ => t.cx.head_const(x).filter(|&k| matches!(decl(k).kind, Kind::Ctor { .. })).map(|k| match show(k) { "Nat.zero" => u32::MAX, "Nat.succ" => u32::MAX - 1, _ => k }) } });
            if a? == b? { return None }
            let path = t.sh(Shape::Path);
            let h = t.check(h, q, path);
            let h = typed(t, h, path, q);
            let a = apart(t, h, q);
            Some(t.mark(key, a))
        }
        _ => None,
    }
}
pub fn check(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> {
    if let Lam(..) = t.cx.n(e) { return Some(lam(t, e, p, s)) }
    let (h, xs) = t.cx.spine(e);
    if match t.cx.n(h) { Const(c, _) => decl(c).proj.is_some(), Proj(..) => true, _ => false } { let (a, s1, p1) = t.infer(e); return Some(t.coerce(a, s1, p1, s, p)) }
    let Const(c, ls) = t.cx.n(h) else { return None };
    if t.l.dec.sure {
        if let Some(r) = transport(t, e, c, &xs, p, s) { return Some(r) }
        if let Some(b) = along_iff(t, c, &xs) { return Some(t.check(b, p, s)) }
        if c == t.known.id && xs.len() == 2 { return Some(t.check(xs[1], p, s)) }
    }
    if let ("Eq.rec" | "Eq.ndrec", false) = (show(c), t.l.dec.sure) { if let Some(k) = t.site(e, "transport") { if let Some(r) = transport(t, e, c, &xs, p, s) { return Some(t.mark(k, r)) } } }
    if show(c) == "Filter.mp_mem" { if let Some(b) = upwards(t, e, ls, &xs) { let (k, a) = (t.site(e, "upwards")?, t.check(b, p, s)); return Some(t.mark(k, a)) } }
    let r = rule(c);
    if r == Some(R::Plain) { if let Some(a) = fold(t, e, p, s, |_| true) { return Some(a) } }
    let r = r.filter(|&r| r != R::Plain);
    if let Some(b) = if r.is_none() { direct_lemma(t, c, ls, &xs) } else { None } { return Some(t.check(b, p, s)) }
    if let (Some(R::Rec), Kind::Rec(d), Pi(..)) = (r, &decl(c).kind, t.cx.n(p)) { if xs.len() <= d.major() && xs.len() >= d.major() - d.indices { let b = t.eta(e, d.major() + 1 - xs.len()); return Some(t.check(b, p, s)) } }
    if let (Some(R::AndI | R::IffI | R::ExI | R::OrI(_)), Pi(..)) = (r, t.cx.n(p)) { let n = if let Some(R::OrI(_)) = r { 3 } else { 4 }; if xs.len() < n { let b = t.eta(e, n - xs.len()); return Some(t.check(b, p, s)) } }
    // a lemma short of an implicit argument, as a function
    let sig = t.use_sig(c, ls).1;
    if let (None, Some(k)) = (r, sig.params.get(xs.len()..).and_then(|ps| ps.iter().rposition(|q| q.mode != Mode::Explicit || matches!(q.kind, PK::Type { .. })))) { let b = t.eta(e, k + 1); return Some(t.check(b, p, s)) }
    match r {
        Some(r @ (R::Inline | R::Aux)) => if let Some(b) = inline(t, c, ls, &xs, r) { return Some(t.check(b, p, s)) },
        Some(r) => if let Some(a) = only_checked(t, e, c, ls, r, &xs, p, s) { return Some(a) },
        None => {}
    }
    let (a, s1, p1) = crate::dec_poly::poly(t, e, c, ls, &xs, r, Some((p, s)))?;
    Some(t.coerce(a, s1, p1, s, p))
}
pub fn infer(t: &mut Tr, e: E) -> Option<(A, Sh, E)> {
    let (h, xs) = t.cx.spine(e);
    let state = |t: &mut Tr| { let p = t.cx.infer(e); let p = t.cx.head_beta(p); (t.shape_of(p, Style::Native, false), p) };
    let (c, ls) = match t.cx.n(h) {
        Lam(..) if xs.is_empty() => { let (s, p) = state(t); let a = t.check(e, p, s); return Some((typed(t, a, s, p), s, p)) }
        Const(c, ls) if decl(c).proj.is_none() => (c, ls),
        Const(..) | Proj(..) => return law(t, e),
        _ => return None,
    };
    if let Some(b) = if t.l.dec.sure { along_iff(t, c, &xs) } else { None } { return Some(t.infer(b)) }
    let r = rule(c);
    match r {
        Some(r @ (R::Inline | R::Aux)) => if let Some(b) = inline(t, c, ls, &xs, r) { return Some(t.infer(b)) },
        Some(R::Twin(_) | R::Plain) | None => {}
        Some(r) => {
            let (s, p) = state(t);
            if matches!(r, R::AndI | R::IffI) && xs.len() == 4 { return Some(t.stated(e, p)) }
            if let Some(a) = only_checked(t, e, c, ls, r, &xs, p, s) { return Some((typed(t, a, s, p), s, p)) }
        }
    }
    crate::dec_poly::poly(t, e, c, ls, &xs, r, None)
}

/// Lean's term with idle casts, unused hypotheses and homogeneous HEq out. It goes under binders by the text alone.
pub fn simplify(t: &mut Tr, e: E) -> E {
    let n = t.cx.n(e);
    if !matches!(n, App(..) | Lam(..) | Let(..) | Proj(..)) { return e }
    if let Some(&r) = t.l.dec.elim.simple.get(&e) { return r }
    deep();
    let r = if let App(..) = n {
        let (f, xs) = t.cx.spine(e);
        let g = simplify(t, f);
        let f = if g != f && matches!(t.cx.n(g), App(..)) { let r = t.cx.apps(g, &xs); return simplify(t, r) } else { g };
        let xs: Vec<E> = xs.iter().map(|&x| simplify(t, x)).collect();
        step(t, f, xs)
    } else if let Some(b) = if let Let(_, _, b) = n { (!loose_has(t, b, 0)).then_some(b) } else { None } { let b = lower(t, b, 0); simplify(t, b)
    } else if let Some((v, b)) = match n { Let(a, v, b) if !settled(t) && t.family(a).is_some_and(|f| f.0 > 0 && t.cx.is_zero(f.1)) => Some((v, b)), _ => None } { let b = t.cx.inst(b, &[v]); simplify(t, b)
    } else if let Some(r) = if let Proj(_, i, x) = n { let x = simplify(t, x); made(t, i as usize, x) } else { None } { r
    } else { let m = match n { Lam(a, b) => Lam(a, simplify(t, b)), Let(a, v, b) => Let(a, simplify(t, v), simplify(t, b)), n => n.map(|x, _| simplify(t, x)) }; t.cx.remk(e, m) };
    t.l.dec.elim.simple.insert(e, r);
    t.l.dec.elim.simple.insert(r, r);
    r
}
/// Field i of x, if x is a pair of hypotheses.
fn made(t: &Tr, i: usize, x: E) -> Option<E> { let (f, xs) = t.cx.spine(x); (xs.len() == 4 && (t.cx.is(f, "PProd.mk") || t.cx.is(f, "And.intro"))).then(|| xs[2 + i]) }
fn statement(t: &mut Tr, a: E) -> bool {
    let Const(c, ls) = t.cx.n(t.cx.head(a)) else { return false };
    let mut r = t.cx.const_type(c, ls);
    while let Pi(_, b) = t.cx.n(r) { r = b }
    matches!(t.cx.n(r), Sort(l) if t.cx.is_zero(l))
}
fn step(t: &mut Tr, f: E, mut xs: Vec<E>) -> E {
    if let Lam(_, b) = t.cx.n(f) { if !loose_has(t, b, 0) { let b = lower(t, b, 0); let r = t.cx.apps(b, &xs[1..]); return simplify(t, r) } }
    if let (Lam(..), false) = (t.cx.n(f), settled(t)) { if is_refl(t, xs[0]) || t.cx.is(xs[0], "HEq.refl") { let r = t.cx.beta(f, &xs); return simplify(t, r) } }
    let Const(c, ls) = t.cx.n(f) else { return t.cx.apps(f, &xs) };
    let name = show(c);
    let again = |t: &mut Tr, f: E, xs: &[E]| { let r = t.cx.beta(f, xs); simplify(t, r) };
    match name {
        "Eq.symm" if xs.len() == 4 => { let (g, ys) = t.cx.spine(xs[3]); if ys.len() == 4 && t.cx.is(g, "Eq.symm") { return ys[3] } if is_refl(t, xs[3]) && !settled(t) { return xs[3] } }
        "PProd.fst" | "PProd.snd" | "And.left" | "And.right" if xs.len() >= 3 => if let Some(r) = made(t, (name.ends_with('d') || name == "And.right") as usize, xs[2]) { return again(t, r, &xs[3..]) },
        "letFun" if xs.len() >= 4 => if let Lam(_, b) = t.cx.n(xs[3]) { if !loose_has(t, b, 0) { let b = lower(t, b, 0); return again(t, b, &xs[4..]) } },
        "Eq.mp" | "Eq.mpr" if xs.len() >= 4 && t.cx.is_zero(t.cx.ls(ls)[0]) => if let Some(r) = cast(t, f, name == "Eq.mpr", &xs) { return simplify(t, r) },
        "Iff.mp" | "Iff.mpr" if xs.len() >= 4 && t.cx.is(xs[2], "forall_comm") => {
            if xs.len() >= 6 { return again(t, xs[3], &[&[xs[5], xs[4]], &xs[6..]].concat()) }
            let ys = t.cx.spine(xs[2]).1;
            if let (4, 3, Some(_)) = (xs.len(), ys.len(), under(t, xs[3], 2)) {
                let Lam(_, inner) = t.cx.n(xs[3]) else { unreachable!() };
                let (a, b) = if name == "Iff.mp" { (ys[1], ys[0]) } else { (ys[0], ys[1]) };
                let (g, b, v) = (t.cx.shift(xs[3], 2), t.cx.shift(b, 1), [t.cx.mk(Var(0)), t.cx.mk(Var(1))]);
                let r = t.cx.beta(g, &v);
                let r = t.cx.remk(xs[3], Lam(b, r));
                return t.cx.remk(inner, Lam(a, r));
            }
        }
        s if s.contains("._to_dual_cast_") && matches!(decl(c).kind, Kind::Thm(_)) => { let v = t.cx.const_value(c, ls).unwrap(); let v = t.cx.beta(v, &xs); if is_refl(t, v) { return v } }
        s if s.ends_with(".noConfusion") && xs.len() >= 2 && !settled(t) => if let Some(r) = confusion(t, &xs) { return simplify(t, r) },
        _ if !settled(t) && crate::kernel::boxed(c).is_some_and(|b| b.unwrap == c && xs.len() > b.n && t.cx.head_const(xs[b.n]) == Some(b.wrap)) => {
            let n = crate::kernel::boxed(c).unwrap().n;
            if let Some(&y) = t.cx.spine(xs[n]).1.get(n) { return again(t, y, &xs[n + 1..]) }
        }
        "eq_of_heq" if xs.len() == 4 && !settled(t) && t.cx.is(xs[3], "id") && t.cx.spine(xs[3]).1.last().is_some_and(|&h| t.cx.is(h, "HEq.refl")) => { let l = t.cx.ls(ls); return t.cx.call("Eq.refl", &l, &xs[..2]) }
        "HEq.symm" if xs.len() == 5 && !settled(t) => {
            let (ys, l) = (t.cx.spine(xs[4]).1, t.cx.ls(ls));
            if t.cx.is(xs[4], "HEq.refl") { return xs[4] }
            if t.cx.is(xs[4], "heq_of_eq") && ys.len() == 4 { let h = t.cx.call("Eq.symm", &l, &ys); let h = simplify(t, h); return t.cx.call("heq_of_eq", &l, &[ys[0], ys[2], ys[1], h]) }
        }
        "HEq.casesOn" | "HEq.rec" if xs.len() >= 7 && !settled(t) && t.cx.is_zero(t.cx.ls(ls)[0]) => if let Some(r) = heq_cases(t, f, name == "HEq.rec", ls, &xs) { return r },
        "heq_of_eq" if xs.len() == 4 && !settled(t) && is_refl(t, xs[3]) => { let l = t.cx.ls(ls); return t.cx.call("HEq.refl", &l, &xs[..2]) }
        s if !settled(t) && s.rsplit('.').next().unwrap().starts_with("hcongr_") && xs.len() >= env().binders(decl(c).ty).len() && level::item_mask(t.l.item).0 != c => { let v = t.cx.const_value(c, ls).unwrap(); return again(t, v, &xs) }
        "eq_of_heq" if xs.len() == 4 => if let Some(r) = homogeneous(t, ls, xs[3]) { return r },
        "Eq.ndrec" | "Eq.rec" | "Eq.casesOn" | "Eq.recOn" if xs.len() >= 6 && t.cx.is_zero(t.cx.ls(ls)[0]) => {
            let on = name.ends_with("On");
            let (bound, m, h) = (if name == "Eq.ndrec" { 1 } else { 2 }, if on { 5 } else { 3 }, if on { 4 } else { 5 });
            if under(t, xs[2], bound).is_some_and(|b| (0..bound as u32).all(|k| !loose_has(t, b, k))) || statement(t, xs[0]) || is_refl(t, xs[h]) { return again(t, xs[m], &xs[6..]) }
            // cases h
            if let (true, true, Some(Pi(a, _))) = (on, xs.len() > 6 && is_refl(t, xs[6]), under(t, xs[2], 2).map(|b| t.cx.n(b))) {
                if t.cx.is(a, "Eq") {
                    let l = t.cx.ls(ls)[1];
                    let s = t.cx.call("Eq.symm", &[l], &[xs[0], xs[1], xs[3], xs[4]]);
                    let s = simplify(t, s);
                    if xs.len() < 8 || !t.cx.is(xs[7], "HEq.refl") { return again(t, xs[5], &[&[s], &xs[7..]].concat()) }
                    let y = t.cx.local(1 << 30, f, 0);
                    let r = again(t, xs[5], &[&[s, y], &xs[8..]].concat());
                    if t.cx.level(r) < 1 << 30 { return r }
                }
            }
            let (mut extra, mut ms) = (xs.split_off(6), [(xs[m], 0)]);
            let less = prune(t, &mut xs[2], bound, &mut ms, &mut extra);
            xs[m] = ms[0].0;
            xs.extend(extra);
            if less && !settled(t) { return step(t, f, xs) }
        }
        _ => if let Some(mut cs) = if rule(c) == Some(R::Cases) { Cases::of(t, c, ls, R::Cases, &xs).filter(|c| !c.extra.is_empty()) } else { None } {
            if decl(c).levels.len() == decl(cs.ind).levels.len() || t.cx.is_zero(t.cx.ls(ls)[0]) {
                let mut ms: Vec<(E, usize)> = cs.minors.iter().enumerate().map(|(i, &m)| (m, cs.fields(i))).collect();
                if prune(t, &mut cs.motive, cs.idx.len() + 1, &mut ms, &mut cs.extra) {
                    cs.minors = ms.iter().map(|m| simplify(t, m.0)).collect();
                    return cs.term(t);
                }
            }
        },
    }
    t.cx.apps(f, &xs)
}
