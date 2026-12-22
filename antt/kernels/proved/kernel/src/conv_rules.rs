








































                cx,
                g,
                kid(a, 0),
                kid(a, 1),
                kid(a, 2),
                kid(b, 0),
                kid(b, 1),
                kid(b, 2),
                m,
            && kids(m, g, cx, none(), a, b, 1, at)
            && knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
            && knot::telescopes(m, g, cx, data::telescope(a), data::telescope(b))
            && same_labels(a, b)
            ),
            _ => conv_cube::heads(m, g, cx, a, b),
            assert!(former(pi) == PI);
            bind(&mut e, kid(a, j));
            e = enter(m, pi);
            j += 1;
            let pi = expose(m, rest);
            let rest = later(m, &e, t);
            PRF => cof::equivalent(m, cx, kid(a, 0), kid(b, 0)),
            return false;
            return false;
            return false;
            return false;
            return knot::eq_opened(m, g, cx, of, x, y);
            return knot::eq_opened(m, g, cx, of, x, y);
            return true;
            return true;
            SUB => boundaries(
            t = kid(t, 1);
            t = text(pi);
            UNIV => conv_cube::one_instance(a, b),
        && cof::equivalent(m, cx, phi, psi)
        && data::count(ty) == decl::np(d) + decl::ni(d, (aux(x) % PAIR) as usize)
        && decl::is_plain(d)
        && under(m, g, cx, phi, given(a), u, v)
        (k == COFT || (tag(a) >= TOP && tag(a) <= HELD)) && cof::equivalent(m, cx, a, b)
        a = knot::whnf(m, g, cx, x);
        advice::conv::found_apart(&mut m.adv, cx, a, b);
        applications(m, g, cx, a, b)
        applied(m, g, cx, a, kid(a, 0), kid(b, 0)) && kids(m, g, cx, none(), a, b, 1, 0)
        aux(a) == aux(b) && kids(m, g, cx, ty, a, b, 0, len(a))
        aux(a) == aux(b) && knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
        b = knot::whnf(m, g, cx, y);
        cof::same_dim(cx, a, b)
        cof::same_dim(cx, kid(a, 1), kid(b, 1)) && knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
        conv_cube::neutrals(m, g, cx, a, b)
        conv_cube::one_instance(a, b)
        data::con_type(m, g, of, aux(a))
        data::record_type(m, g, cx, ty)
        dom
        eta_ext(m, g, cx, ty, a, b)
        eta_pi(m, g, cx, ty, a, b)
        eta_sub(m, g, cx, ty, a, b)
        expose(m, dom)
        false
        false
        false
        former(b) == EXT && aux(text(a)) == aux(text(b)) && extensions(m, g, cx, a, b)
        former(b) == PI && pis(m, g, cx, a, b)
        given(data::entry(m, rt, a, k))
        given(part(m, rest, 0))
        if !advice::conv::begin_link(&mut m.adv, &m.memo, g, cx, of, x, y) {
        if !advice::conv::end_link(&mut m.adv, a, b) {
        if !eta_field(m, g, cx, rt, a, b, k) {
        if !kids(m, g, cx, ty, p, q, 0, k) {
        if is_none(rt) { rt } else { data::telescope(rt) }
        if k != skip && !one_kid(m, g, cx, ty, a, b, from, k) {
        if len(p) == 0 {
        if same(kid(p, k), kid(q, k)) {
        if tag(p) != CON || tag(p) != tag(q) || aux(p) != aux(q) || len(p) != len(q) {
        if tag(t) == PI {
        inst(m, ty, 0, z),
        is_record_type(b)
        is_record_type(ty) && eta_record(m, g, cx, ty, a, b)
        k += 1;
        k += 1;
        k += 1;
        kid_type(m, g, cx, ty, a, from, k)
        knot::opened(m, g, cx, kid(a, k)),
        knot::opened(m, g, cx, kid(b, k)),
        knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
        knot::spines(m, g, cx, kid(a, at), kid(b, at))
        knot::type_of(m, g, cx, if advice::conv::is_neutral(a) { a } else { b })
        knot::type_of(m, g, cx, kid(ty, 0))
        let (cod, p, q) = (inst(m, ty, 1, x), app(m, a, x), app(m, b, x));
        let (p, q) = (inst(m, a, 1, x), inst(m, b, 1, x));
        let (p, q) = (peeled(m, g, a), peeled(m, g, b));
        let (x, y, of) = opened_kids(m, g, cx, ty, p, q, 0, k);
        let k = len(p) - 1;
        let rt = data::record_type(m, g, cx, of);
        let x = mk0(m, STAR, 0);
        let x = mk0(m, STAR, 0);
        match tag(a) {
        mk1(m, HOW, 0, if advice::conv::is_neutral(a) { a } else { b })
        mk2(m, EAPP, 0, a, z),
        mk2(m, EAPP, 0, b, z),
        native::peel(m, g, v)
        none()
        none()
        none()
        of
        return argument_type(m, g, cx, a, k);
        return chain;
        return conv_cube::eta(m, g, cx, ty, a, b);
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return found;
        return native::equal(a, b);
        return pi;
        return rest;
        return tag(a) == NIL && tag(b) == NIL;
        return true;
        return true;
        return true;
        return true;
        return true;
        return true;
        return true;
        return true;
        return under(m, g, cx, kid(dom, 0), given(cod), p, q);
        return under(m, g, cx, kid(dom, 0), none(), p, q);
        store::put(&mut m.memo, MEMO_SPINES, cx, a, b, none(), a);
        t = kid(t, 0);
        tag(a) == REC && kids(m, g, cx, ty, a, b, 1, 0)
        ty
        ty
        ty
        ty = told(m, of, x, y, a, b);
        v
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
        } else {
    (x, y, of)
    );
    );
    advice::conv::at_kid(&mut m.adv, a, k);
    advice::conv::compared(&mut m.adv);
    boundaries(m, g, cx, p, phi, u, q, psi, v)
    decl::nc(d) == 0
    dom
    given(domain_after(m, chain, a, from, k))
    if !advice::conv::met_again(&mut m.adv, whole, a, b) {
    if !is_none(store::get(&m.memo, MEMO_SPINES, cx, a, b, none())) {
    if !knot::eq(m, g, cx, none(), dom, other) {
    if !knot::eq(m, g, cx, none(), dom, other) {
    if !neutrals(m, g, cx, x, y) {
    if advice::conv::apart(&mut m.adv, cx, a, b) {
    if at > 0 && at < len(a) && advice::conv::by_spines(g, kid(a, 0), kid(a, at), kid(b, at)) {
    if cof::holds(m, cx, kid(ty, 1)) {
    if former(a) != PI || former(b) != PI {
    if former(a) == PI {
    if former(dom) == PRF {
    if former(rest) == PI {
    if former(ty) == PI {
    if former(ty) == PI || former(ty) == EXT || tag(ty) == SUB {
    if is_empty(m, g, ty) {
    if is_empty(m, g, ty) {
    if is_none(chain) {
    if is_none(found) {
    if is_none(of) {
    if is_none(p) || is_none(q) || !knot::eq(m, g, cx, none(), p, q) {
    if is_none(pi) {
    if is_none(rest) {
    if is_none(ty) && advice::conv::needs_type(x, y) {
    if is_none(ty) {
    if k != tag(b) || len(a) != len(b) {
    if k == DIMT || tag(a) == I0 || tag(a) == I1 {
    if knot::spines(m, g, cx, a, b) {
    if native::is_literal(a) && native::is_literal(b) {
    if native::is_literal(v) {
    if same(a, b) && infers(a) {
    if same(a, b) {
    if same(kid(a, k), kid(b, k)) {
    if tag(a) != CON && tag(a) != REC {
    if tag(a) != tag(b) || len(a) != len(b) {
    if tag(dom) == PRF {
    if tag(dom) == PRF {
    if tag(ty) == VTY || tag(ty) == FCOM {
    if tag(x) != DATA || data::is_open(g, aux(x) / PAIR) {
    if yes {
    k == data::width(a) && k == data::width(b)
    knot::eq(m, g, cx, given(cod), p, q)
    knot::eq(m, g, cx, given(family), p, q)
    knot::eq(m, g, cx, given(kid(ty, 0)), p, q)
    knot::eq(m, g, cx, none(), a, b)
    knot::eq(m, g, cx, none(), p, q)
    knot::eq_opened(m, g, cx, given(p), x, y)
    knot::eq_opened(m, g, cx, none(), x, y)
    knot::eq_opened(m, g, cx, of, x, y)
    knot::eq_opened(m, g, cx, ty, x, y)
    knot::telescopes(m, g, cx, p, q)
    knot::whnf(m, g, cx, found)
    leave(m, e);
    let (a, b) = (expose(m, a), expose(m, b));
    let (a, b) = (peeled(m, g, a), peeled(m, g, b));
    let (cod, p, q) = (inst(m, ty, 1, x), app(m, a, x), app(m, b, x));
    let (dom, other) = (domain(m, a), domain(m, b));
    let (dom, other) = (part(m, a, 0), part(m, b, 0));
    let (family, p, q) = (
    let (p, phi, u) = (inst(m, a, 0, z), inst(m, a, 1, z), inst(m, a, 2, z));
    let (p, q) = (inst(m, a, 1, x), inst(m, b, 1, x));
    let (p, q) = (inst(m, a, 1, x), inst(m, b, 1, x));
    let (p, q) = (knot::type_of(m, g, cx, a), knot::type_of(m, g, cx, b));
    let (p, q) = (mk1(m, OUTS, 0, a), mk1(m, OUTS, 0, b));
    let (p, q) = (mk1(m, PROJ, l, a), mk1(m, PROJ, l, b));
    let (q, psi, v) = (inst(m, b, 0, z), inst(m, b, 1, z), inst(m, b, 2, z));
    let (x, y) = (
    let (x, y) = (expose(m, a), expose(m, b));
    let (x, y) = (knot::opened(m, g, cx, p), knot::opened(m, g, cx, q));
    let (x, y) = (knot::whnf(m, g, cx, a), knot::whnf(m, g, cx, b));
    let (x, y, of) = opened_kids(m, g, cx, ty, a, b, from, k);
    let at = eval::principal_at(g, a);
    let chain = field_types(m, g, cx, ty, a);
    let cx = cof::narrow(cx, marks(a) | marks(b));
    let cx = cof::narrow(cx, marks(a) | marks(b));
    let d = data::declaration_of(m, g, x);
    let dom = domain(m, ty);
    let dom = later(m, &e, kid(t, 0));
    let dom = part(m, pi, 0);
    let found = if tag(ty) == HOW {
    let k = if tag(a) == FVAR { tag(kid(a, 0)) } else { NONE };
    let k = tag(a);
    let l = data::label(rt, k);
    let mut e = enter(m, chain);
    let mut k = 0;
    let mut k = 0;
    let mut k = from;
    let mut t = text(chain);
    let of = if advice::conv::needs_type(x, y) {
    let of = made(m, g, cx, ty, a, a);
    let pi = knot::type_of(m, g, cx, kid(a, 0));
    let rest = knot::whnf(m, g, cx, rest);
    let rest = type_of::along(m, g, cx, pi, a, 1, k);
    let ty = if advice::conv::needs_type(x, y) {
    let ty = negative(m, g, cx, ty);
    let ty = negative(m, g, cx, ty);
    let x = data::head(ty);
    let x = fresh(m, cx, dom, a, a, b);
    let x = fresh(m, cx, dom, a, a, b);
    let x = fresh(m, cx, dom, ty, a, b);
    let x = fresh(m, cx, ty, ty, ty, ty);
    let y = fresh(m, cx, ty, x, x, x);
    let yes = functions(m, g, cx, a, b);
    let z = fresh_dim(m, cx, a, a, b);
    let z = fresh_dim(m, cx, ty, a, b);
    loop {
    store::put(&mut m.memo, MEMO_SPINES, cx, a, b, none(), a);
    tag(t) == FVAR || (tag(t) >= DEF && tag(t) <= ELIM)
    tag(v) == RECTY || tag(v) == TUPLETY
    true
    true
    true
    while k < data::width(a) && k < data::width(b) && data::label(a, k) == data::label(b, k) {
    while k < data::width(rt) {
    while k < len(a) {
    while tag(t) != PI || j != k {
    while tag(t) == APP || tag(t) == CASES || tag(t) == PROJ || is_closure(t) {
    yes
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
    }
    }
    }
    }
    }
    } else if !is_none(ty) {
    } else if former(a) == EXT {
    } else if former(ty) == EXT {
    } else if is_record_type(a) {
    } else if k == APP || k == CASES {
    } else if k == EAPP {
    } else if k == OUTS {
    } else if k == PROJ {
    } else if k >= DEF && k <= ELIM {
    } else if tag(a) != tag(b) {
    } else if tag(a) == CON {
    } else if tag(a) == CON {
    } else if tag(ty) == SUB {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    };
    };
    };
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
// Arguments and fields. A type is made only for two that may both be introductions.
// Copyright 2026 Anthropic PBC
// Head forms.
// Neutrals.
// SPDX-License-Identifier: Apache-2.0
// η.
//! The rules of conversion: congruence and η. Their premises go back to `conv::eq`.
/// `A [φ ↦ u]` and `B [ψ ↦ v]`.
/// `fields`, for a long chain such as a numeral or a list: it goes down the last fields in a loop, for as long as advice says.
/// A type in head form as a Π, an extension type, a subtype or a record type; else none.
/// A type in head form is a sort of a declaration with no constructor and no index (E5).
/// Congruence on two neutrals, whose types are not known to be equal.
/// It is written as eliminations of a variable or a constant, so it has one type.
/// Kid `k` of each side, opened, and their type.
/// Of two RECTY or TUPLETY.
/// The domain of a Π, exposed if it is [φ].
/// The domain of such a chain that comes after the kids of `a` from `j` up to `k`.
/// The head form of the type of `a` and `b`, or none.
/// The heads of two applications. Two fields of calls that are met again under other arguments are compared once, as functions.
/// The kids from `from` on, but for `skip`.
/// The rules that go by the type, which is in head form.
/// The same of two principals, remembered.
/// The type of kid `k` of a CON or a REC of the type `ty`, or of an application; or none.
/// The type of kid `k` of an application, or none.
/// The types of the fields of a CON or a REC of the type `ty`, as the domains of a chain of PI; or none.
/// Two APP or two CASES of one length. A scrutinee that is neutral comes first, and is not unfolded.
/// Two dimensions or two cofibrations.
/// Two head forms that are neither neutral nor introductions with η.
/// Two literals, CON or REC.
/// Two neutrals have one type, and are equal at it.
/// Two telescopes.
/// Two variables of the type are equal, so any two elements are.
/// What tells the type of `x` and `y`, to which `a` and `b` were computed.
fn applications(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
fn applied(m: &mut M, g: &G, cx: T, whole: T, a: T, b: T) -> bool {
fn argument_type(m: &mut M, g: &G, cx: T, a: T, k: usize) -> T {
fn boundaries(m: &mut M, g: &G, cx: T, a: T, phi: T, u: T, b: T, psi: T, v: T) -> bool {
fn domain(m: &mut M, pi: T) -> T {
fn domain_after(m: &mut M, chain: T, a: T, mut j: usize, k: usize) -> T {
fn eta_ext(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
fn eta_field(m: &mut M, g: &G, cx: T, rt: T, a: T, b: T, k: usize) -> bool {
fn eta_pi(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
fn eta_record(m: &mut M, g: &G, cx: T, rt: T, a: T, b: T) -> bool {
fn eta_sub(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
fn extensions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
fn field_types(m: &mut M, g: &G, cx: T, ty: T, a: T) -> T {
fn functions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
fn infers(mut t: T) -> bool {
fn is_empty(m: &mut M, g: &G, ty: T) -> bool {
fn is_record_type(v: T) -> bool {
fn kid_type(m: &mut M, g: &G, cx: T, ty: T, a: T, from: usize, k: usize) -> T {
fn kids(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, skip: usize) -> bool {
fn negative(m: &mut M, g: &G, cx: T, ty: T) -> T {
fn one_kid(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, k: usize) -> bool {
fn opened_kids(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, k: usize) -> (T, T, T) {
fn peeled(m: &mut M, g: &G, v: T) -> T {
fn pis(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
fn same_labels(a: T, b: T) -> bool {
pub fn atoms(m: &mut M, cx: T, a: T, b: T) -> bool {
pub fn eta(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn fields(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn heads(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn links(m: &mut M, g: &G, cx: T, mut ty: T, mut a: T, mut b: T) -> bool {
pub fn made(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> T {
pub fn neutrals(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn one_element(m: &mut M, g: &G, cx: T, ty: T) -> bool {
pub fn spines(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn telescopes(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn told(m: &mut M, ty: T, a: T, b: T, x: T, y: T) -> T {
use crate::conv_base::*;
use crate::prelude::*;
use crate::{cof, conv_cube, data, decl, eval, native, type_of};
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
}
}
}
}
}
}
