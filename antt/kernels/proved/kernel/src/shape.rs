

























            aux(c),
            c: k,
            d,
            face,
            kid(c, 0),
            kid(c, 1),
            kid(c, 2),
            let nil = mk0(m, NIL, 0);
            let rest = after(m, s, 1);
            LIST,
            lv,
            m,
            marks,
            s = cons(m, nil, rest);
            system,
            under: decl::dims(c),
        ),
        c: p.c,
        d: p.d,
        equation(kid(faces, i), p.under);
        face = mk2(m, COR, 0, kid(faces, i), face);
        i += 1;
        i += 1;
        i -= 1;
        if aux(kid(fields, j)) == 0 {
        j += 1;
        j += 1;
        kid(c, 3),
        kid(c, 4),
        kids_avoid(m, id, t);
        knot::avoids(m, id, kid(t, i));
        knot::read_boundary(m, p.d, p.lv, p.c, p.under, t, len(kid(field, 0)), false)
        let a = again(m, p, kid(terms, i), 0, false);
        let a = knot::subst(m, none(), t, id);
        let b = knot::subst(m, none(), t, s);
        let rs = mk0(m, LIST, 0);
        let t = field_text(m, d, kid(fields, j));
        let x = mk0(m, NAT, 0);
        lv: p.lv,
        m,
        mk0(m, NAT, aux(d)),
        mk1(m, LIST, NONE as u64, t)
        mk6(
        out.push(mk0(m, NAT, if same(a, b) { 0 } else { 1 }));
        out.push(read_argument(m, p, kid(xs, j), decl::field(c, j)));
        Place {
        read_con(m, p, (aux(t) % PAIR) as usize, t, rs)
        read_fcoe(m, p, t)
        read_field(m, p, t, length)
        read_hcom(m, p, t)
        read_lam(m, p, t, length - 1)
        read_path(m, p, t)
        read_tubes(m, p, t)
        return (mk0(m, BOT, 0), mk0(m, LIST, ABORT as u64));
        return kid(field, 0);
        return mk0(m, LIST, ABORT as u64);
        return read_lam(m, p, t, 0);
        shaped((aux(r) as usize) < n)
        shaped(aux(kid(t, i)) as usize + i == all);
        shaped(aux(t) / PAIR != aux(id))
        shaped(aux(t) / PAIR == aux(d));
        shaped(aux(t) == 0);
        shaped(tag(data::head(t)) == PATHCON);
        shaped(tag(kid(phi, 1)) == BVAR)
        shaped(tag(kid(t, i)) == BVAR);
        shaped(tag(r) == I1)
        shaped(tag(t) == LAM);
        store::put(&mut m.memo, MEMO_AVOIDS, id, t, none(), none(), id)
        system = mk5(m, LIST, SPLIT as u64, kid(faces, i), a, face, system, x);
        under: p.under + 1,
        }
        },
    (aux(h) % PAIR) as usize
    (face, system)
    );
    );
    advice::data::grammar(&mut m.adv, d, c, system);
    advice::tick(&mut m.adv, 64);
    assert!(len(terms) == i);
    c: usize,
    chain(m, PI, kid(field, 0), last)
    d: T,
    dimension(kid(phi, 0), n);
    dimension(kid(phi, 1), n);
    equation(kid(faces, i), p.under);
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, FCOE as u64, out)
    finish(m, LIST, HCOM as u64, out)
    i -= 1;
    if aux(field) == 0 {
    if aux(field) == 0 {
    if i == 0 {
    if len(t) != 0 && is_none(store::get(&m.memo, MEMO_AVOIDS, id, t, none(), none())) {
    if tag(kid(phi, 0)) != BVAR {
    if tag(r) == BVAR {
    if tag(t) == ABORT {
    if tag(t) == CON || tag(t) == CON1 || DATA <= tag(t) && tag(t) <= TCOE {
    if tag(t) == LAM {
    if tubes {
    knot::avoids(m, id, row);
    knot::read_boundary(m, p.d, p.lv, p.c, p.under, t, length, tubes)
    length: usize,
    let (face, system) = read_faces(
    let (row, id) = (
    let a = again(m, p, kid(t, 1), 0, true);
    let all = decl::np(p.d) + decl::nf(decl::con(p.d, p.c)) + p.under;
    let args = arguments(m, t, 0);
    let args = read_arguments(m, p, xs, c);
    let b = again(m, p, kid(t, 3), 0, true);
    let body = again(m, deeper(p), kid(t, 0), length, false);
    let c = decl::con(d, k);
    let c = decl::con(p.d, k);
    let c = decl::con(p.d, p.c);
    let class = mk0(m, NAT, aux(t));
    let first = decl::np(p.d) + decl::nf(decl::con(p.d, k));
    let h = data::head(t);
    let i = aux(data::head(t)) as usize;
    let id = shift(m, 0);
    let indices = arguments(m, ty, decl::np(p.d));
    let j = decl::nf(c) - 1 - (i - p.under);
    let j = number(m, j);
    let k = aux(field) as usize - 1;
    let k = number(m, k);
    let k = own(m, p, t);
    let k = own(m, p, ty);
    let last = chain(m, CONS, kid(field, 1), nil);
    let levels = level::put_in(m, none(), kid(h, 0));
    let marks = read_marks(m, d, kid(c, 0));
    let mut face = kid(faces, i);
    let mut i = 0;
    let mut i = 0;
    let mut i = len(faces);
    let mut j = 0;
    let mut j = 0;
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = sort_parts(m, deeper(p), kid(kid(t, 2), 0));
    let mut out = sort_parts(m, p, kid(t, 2));
    let mut s = id;
    let mut system = again(m, p, kid(terms, i), 0, false);
    let nil = mk0(m, NIL, 0);
    let p = Place { d, lv, c, under };
    let rs = arguments(m, t, first);
    let x = mk0(m, NAT, aux(t));
    let xs = slice(m, LIST, 0, t, 1 + decl::np(p.d), 1 + first);
    lv: T,
    m: &mut M,
    mk2(m, LIST, BVAR as u64, j, args)
    mk2(m, LIST, LAM as u64, class, body)
    mk3(m, LIST, CON as u64, k, args, rs)
    mk5(m, LIST, SPLIT as u64, kid(t, 0), a, kid(t, 2), b, x)
    out
    out.push(again(m, p, kid(t, 3), 0, false));
    out.push(again(m, p, kid(t, 4), 0, true));
    out.push(again(m, p, kid(t, 5), 0, false));
    out.push(indices);
    out.push(kid(t, 0));
    out.push(kid(t, 0));
    out.push(kid(t, 1));
    out.push(kid(t, 1));
    out.push(kid(t, 3));
    out.push(number(m, k));
    Place {
    pub c: usize,
    pub d: T,
    pub lv: T,
    pub under: usize,
    read_con(m, p, k, xs, rs)
    row
    shaped(aux(decl::field(c, j)) != 0);
    shaped(aux(h) / PAIR == aux(p.d));
    shaped(data::count(t) >= decl::np(p.d));
    shaped(decl::sort(c) < decl::ns(d));
    shaped(i - p.under < decl::nf(c));
    shaped(k < decl::ns(d));
    shaped(k < p.c);
    shaped(len(indices) == decl::ni(p.d, k));
    shaped(len(kid(c, 1)) == decl::ni(d, decl::sort(c)));
    shaped(len(kid(decl::field(c, j), 0)) == length + len(args));
    shaped(len(kid(field, 1)) == decl::ni(d, k));
    shaped(len(out[1]) != 0);
    shaped(level::equal(levels, p.lv));
    shaped(p.under <= i);
    shaped(tag(data::head(ty)) == DATA);
    shaped(tag(kid(t, 2)) == LAM);
    shaped(tag(phi) == CEQ);
    shaped(tag(t) == SPLIT);
    slice(m, LIST, 0, t, 1 + n, 1 + data::count(t))
    t: T,
    tubes: bool,
    under: usize,
    want(first < data::count(t), CONSTRUCTOR_ARITY);
    want(it, INVALID_SIGNATURE)
    want(len(rs) == decl::dims(c), CONSTRUCTOR_ARITY);
    want(len(xs) == decl::nf(c), CONSTRUCTOR_ARITY);
    while i < decl::np(p.d) {
    while i < len(t) {
    while i > 0 {
    while j < len(fields) {
    while j < len(xs) {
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
    } else if length > 0 {
    } else if tag(data::head(t)) == BVAR {
    } else if tag(r) != I0 {
    } else if tag(t) == CON {
    } else if tag(t) == HCOM {
    } else if tag(t) == LCOE {
    } else {
    } else {
#[derive(Clone, Copy)]
) -> T {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A boundary term is read into LIST nodes, whose aux is the tag of the former:
//! HCOM [NAT sort, [indices], r, s, φ, N, b]; FCOE [NAT sort, [indices], r, s, m]; ABORT []; SPLIT [φ, m, ψ, m', NAT aux].
//! NONE [t]; BVAR [NAT field, [arguments]]; CON [NAT constructor, [boundary terms], [dimensions]]; LAM [NAT class, m];
//! The rules that go by the shape of a declaration, on the loader's tree.
/// [NAT sort, [indices]] of a sort of the declaration.
/// A system of tubes, or else a boundary term that still takes `length` arguments.
/// after the fields.
/// No node of the tree names the data declaration whose id is the aux of `id`.
/// S10: a field is marked unless it stays the same with NIL for the external fields before it.
/// S6: an equation on the `n` dimensions, which can hold.
/// The arguments of an application, but for the first `n`.
/// The disjunction of the faces, and the system of their terms.
/// The first six kids of the row of constructor `k`: fields, target, dimensions, face, boundary and marks.
/// The number of the sort or constructor at the head, which is the declaration's own, at its levels and parameters.
/// The texts of a field as one. The counts of a recursive field are tested.
/// Where a boundary term stands: in the declaration `d`, whose own levels are `lv`, at constructor `c`, with `under` variables
fn again(m: &mut M, p: Place, t: T, length: usize, tubes: bool) -> T {
fn arguments(m: &mut M, t: T, n: usize) -> T {
fn deeper(p: Place) -> Place {
fn dimension(r: T, n: usize) {
fn equation(phi: T, n: usize) {
fn field_text(m: &mut M, d: T, field: T) -> T {
fn kids_avoid(m: &mut M, id: T, t: T) {
fn own(m: &mut M, p: Place, t: T) -> usize {
fn read_argument(m: &mut M, p: Place, t: T, field: T) -> T {
fn read_arguments(m: &mut M, p: Place, xs: T, c: T) -> T {
fn read_con(m: &mut M, p: Place, k: usize, xs: T, rs: T) -> T {
fn read_faces(m: &mut M, p: Place, faces: T, terms: T) -> (T, T) {
fn read_fcoe(m: &mut M, p: Place, t: T) -> T {
fn read_field(m: &mut M, p: Place, t: T, length: usize) -> T {
fn read_hcom(m: &mut M, p: Place, t: T) -> T {
fn read_lam(m: &mut M, p: Place, t: T, length: usize) -> T {
fn read_marks(m: &mut M, d: T, fields: T) -> T {
fn read_path(m: &mut M, p: Place, t: T) -> T {
fn read_tubes(m: &mut M, p: Place, t: T) -> T {
fn shaped(it: bool) {
fn sort_parts(m: &mut M, p: Place, ty: T) -> Vec<T> {
pub fn avoids(m: &mut M, id: T, t: T) {
pub fn constructor(m: &mut M, d: T, lv: T, k: usize) -> T {
pub fn read_boundary(
pub struct Place {
use crate::open_text::*;
use crate::prelude::*;
use crate::{data, decl, level};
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
