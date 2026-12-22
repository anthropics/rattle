











































                    kan_type::coe_fcom(m, g, v, z, ty)
                    short
                0,
                FCOM,
                if is_none(short) {
                kid(v, 0),
                kid(v, 1),
                kid(v, 3),
                kid(v, 4),
                kid(v, 5),
                let short = kan_type::coe_composed(m, cx, v, z, ty);
                m,
                }
                } else {
            && !is_none(kid(x, 0))
            && decl::dims(row) == 0
            && decl::sort(row) == second(v)
            && len(kid(kid(t, 0), 0)) as u64 == decl::levels(d)
            && len(kid(x, 0)) as u64 == decl::levels(d) + 1
            && tag(decl::face(row)) == BOT
            ),
            0,
            _ => coe_declared(m, g, cx, v, z, ty),
            _ => hcom_declared(m, g, cx, v, ty),
            f = app(m, f, h);
            FCOM => kan_type::hcom_fcom(m, g, v, ty),
            FCOM => {
            FHCOM,
            kan_type::record(m, g, v, z, rt, none())
            kid(t, k)
            kid(v, 0),
            kid(v, 1),
            kid(v, 3),
            kid(v, 4),
            kid(v, 5),
            knot::opened(m, g, cx, kid(t, k))
            let h = hypothesis(m, d, row, v, t, j, aux(decl::field(row, j)) - 1);
            m,
            none()
            return false;
            return false;
            return false;
            return false;
            return mk1(m, DATA, aux(v), kid(v, 0));
            return rt;
            return x;
            rt
            slice(m, CON, aux(v), x, 0, len(x))
            slice(m, TUPLE, 0, v, 1 + decl::ne(d), len(v) - 1),
            slice(m, TUPLE, 0, v, 1, 1 + decl::ne(d)),
            ty,
            UNIV => kid(v, 3),
            UNIV => mk5(
            VTY => kan_type::coe_v(m, g, v, z, ty),
            VTY => kan_type::hcom_v(m, g, v, ty),
            }
        !data::is_open(g, aux(x) / PAIR)
        && aux(field) != 0
        && aux(kid(marks, 0)) == 0
        && decl::is_simple(field)
        && len(marks) == 1
        && stays(m, g, cx, ty, t)
        && top(t) == 0
        && tubes_match(m, g, clauses, kid(v, 4), t, true);
        &mut vals,
        )
        );
        1 + decl::np(d) + decl::nf(row),
        1 + decl::np(d) + decl::nf(row),
        1 + decl::np(d),
        _ => none(),
        _ => none(),
        advice::kan::found_not_ground(&mut m.adv, cx, v);
        APP if tag(kid(t, 0)) == PATHCON => tcoe_path(m, d, v, t),
        as_con(m, g, it)
        assert!(tag(v) == ELIM1);
        aux(kid(t, 0)) / PAIR == aux(x) / PAIR && decl::sort(c) == second(x) && decl::dims(c) > 0
        aux(t) / PAIR == aux(v) / PAIR
        aux(x),
        base: none(),
        COE => coe(m, g, cx, v),
        CON => tcoe_point(m, d, v, t),
        con: aux(kid(t, 0)),
        con: aux(t),
        data::declaration_of(m, g, v),
        data::declaration_of(m, g, v);
        data::declaration_of(m, g, v);
        dims: listed(m, t, from),
        dims: mk0(m, NIL, 0),
        elim_path(m, d, v, t)
        eliminated(m, g, v);
        f = app(m, f, kid(t, 1 + decl::np(d) + j));
        f = mk2(m, EAPP, 0, f, kid(t, k));
        f,
        FCOE => kan_data::tcoe_fcoe(m, d, v, t),
        FCOE,
        FHCOM => kan_data::tcoe_fhcom(m, d, v, t),
        fields: slice(m, TUPLE, 0, t, 0, len(t)),
        fields: slice(m, TUPLE, 0, t, 1 + decl::np(d), from),
        finish(m, APP, 0, kids)
        finish(m, APP, 0, kids)
        finish(m, APP, 0, kids)
        ground(m, g, cx, it)
        HCOM => hcom(m, g, cx, v),
        hcom_con(m, g, v, d, ty, con)
        hcom_plain(m, g, cx, v, d, ty)
        if !knot::kan_stays(m, g, cx, ty, kid(t, k)) {
        if aux(decl::field(row, j)) != 0 {
        if aux(kid(marks, k)) != 0 {
        if is_none(rt) {
        if is_none(x) {
        if len(a) + len(b) == 0 {
        if tag(it) != tag(like) || aux(it) != aux(like) {
        if whole && !same(it, like) && !(tag(it) == BIG && native::equal(it, like)) {
        j += 1;
        k += 1;
        k += 1;
        k += 1;
        k += 1;
        k += 1;
        k -= 1;
        kan_data::elim_fcoe(m, d, x, e, t)
        kan_data::elim_fhcom(m, g, d, x, e, ix, t)
        kan_type::coe_ext(m, g, v, z, ty)
        kan_type::coe_pi(m, g, v, z, ty)
        kan_type::hcom_ext(m, v, ty)
        kan_type::hcom_pi(m, g, v, ty)
        kan_type::record(m, g, v, above(top(v), rt), rt, marks)
        kid(cx, 1)
        kid(v, 0),
        kid(v, 1),
        kid(v, 3),
        kid(x, 0),
        kids.push(finish(m, CASES, 0, shared));
        kids.push(if tag(kid(t, k)) == PROJ {
        kids.push(kid(v, 3));
        kids.push(x);
        knot::whnf(m, g, cx, kid(v, 5)),
        knot::whnf(m, g, cx, t)
        l = expose(m, kid(l, 1));
        l = mk2(m, CONS, 0, kid(t, k), l);
        LCOE => lcoe(m, g, cx, v),
        len(t) == 1 + decl::np(d) + decl::nf(c) + decl::dims(c)
        let (e, ix) = (
        let (shared, mut kids) = (spine(m, ELIM, v, a), buffer(m));
        let e = slice(m, TUPLE, 0, v, 1, 1 + decl::ne(d));
        let first = mk0(m, NAT, 0);
        let indices = applied(m, kid(v, 4), kid(v, 3));
        let it = tube_at(m, g, kid(clauses, k), tube, whole);
        let marks = mk1(m, LIST, 0, first);
        let mut kids = spine(m, DATA, v, a);
        let mut kids = spine(m, PATHCON, v, a);
        let rt = data::record_type(m, g, cx, ty);
        let rt = data::record_type(m, g, cx, ty);
        let ty = data::entry(m, rt, t, k);
        let ty = knot::whnf(m, g, cx, ty);
        let x = knot::kan_ground(m, g, cx, kid(v, k));
        let x = written(m, g, cx, kid(v, 0));
        lv: kid(x, 0),
        m,
        match tag(ty) {
        match tag(ty) {
        method_at_fields(m, d, row, v, t),
        mk2(m, CAND, 0, rest, kid(cx, 1))
        mk6(
        native::peel(m, g, v)
        none()
        none()
        none()
        none()
        none()
        out.push(kid(l, 0));
        p,
        push_kids(&mut kids, b, 0, len(b));
        push_kids(&mut kids, b, 0, len(b));
        push_kids(&mut kids, b, 0, len(b));
        push_list(m, &mut kids, kid(v, 3));
        rest
        return cx;
        return d;
        return false;
        return false;
        return false;
        return false;
        return if advice::kan::is_leaf(v) { v } else { none() };
        return if is_none(rt) {
        return if tag(x) == TUPLE {
        return is_numeral(d, t);
        return kan_data::tcoe_con(m, d, v, &c);
        return kid(v, 3);
        return known;
        return mk3(m, DATA1, aux(v), kid(v, 0), kid(v, 1), indices);
        return native::fold(m, g, v);
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return t;
        return true;
        return w;
        row,
        row,
        slice(m, TUPLE, 0, t, 0, len(t))
        t
        t
        t,
        TCOE => tcoe(m, g, cx, v),
        UNCON => uncon(m, g, cx, v),
        v
        vals,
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
        } else {
        } else {
        });
        };
        };
    )
    );
    );
    );
    );
    );
    );
    );
    advice::kan::end_grounding(&mut m.adv, cap, found);
    advice::stack(&m.adv);
    advice::tick(&mut m.adv, 4);
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!data::is_open(g, aux(v) / PAIR));
    assert!(!data::is_open(g, aux(x) / PAIR));
    assert!(aux(con) / PAIR == aux(data::head(ty)) / PAIR);
    assert!(aux(t) / PAIR == aux(data::head(ty)) / PAIR && len(t) == decl::nf(c));
    assert!(data::count(ty) == decl::np(d) + decl::ni(d, second(x)));
    assert!(k < PAIR);
    assert!(len(v) == 2 + decl::ne(d) + decl::ni(d, second(x)));
    assert!(tag(fields) == TUPLE);
    assert!(tag(l) == NIL);
    assert!(tag(rt) == TUPLETY);
    assert!(tag(v) == APP && tag(x) == ELIM);
    assert!(tag(v) == TCOE);
    assert!(top(data::head(ty)) <= z);
    assert!(top(x) <= z);
    c
    codes::all(m)
    d
    d
    decl::nf(c) == 1
    f
    f
    fields_stay(m, g, cx, rt, decl::com_marks(c), t)
    finish(m, CON, aux(v), kids)
    finish(m, TUPLE, 0, kids)
    if !advice::kan::begin_grounding(&mut m.adv, cap) {
    if !is_none(known) || advice::kan::not_ground(&mut m.adv, cx, v) {
    if !is_none(store::get(&m.memo, MEMO_STAYS, cx, ty, t, none())) {
    if !is_none(t) {
    if !stays_anew(m, g, cx, ty, t) {
    if advice::cut(&m.adv) {
    if advice::cut(&m.adv) {
    if advice::cut(&m.adv) {
    if advice::tick(&mut m.adv, 1) {
    if data::is_open(g, aux(v) / PAIR) {
    if decl::is_closed(d) {
    if found { t } else { none() }
    if is_none(d) {
    if is_none(d) {
    if is_none(d) {
    if is_none(d) || !decl::is_plain(d) {
    if is_none(w) {
    if len(v) == 0 {
    if native::is_literal(v) {
    if tag(a) != TUPLE || tag(b) != TUPLE {
    if tag(con) != CON {
    if tag(cx) != CAND || top(cx) <= z {
    if tag(decl::face(row)) == BOT {
    if tag(t) != CON {
    if tag(t) != TUPLE || !advice::kan::projects(t) {
    if tag(t) == APP && tag(kid(t, 0)) == PATHCON {
    if tag(t) == CON {
    if tag(v) != CON {
    if tag(v) != NAT && tag(v) != BIG {
    if tag(v) == CON1 {
    if tag(v) == DATA1 {
    if tag(v) == FCOE {
    if tag(x) != DATA {
    if top(kid(cx, 1)) > z {
    if whole {
    it
    kan_data::coe_data(m, d, data::head(ty), v, p, f)
    kan_data::land(m, d, v)
    kan_data::tcoe_con(m, d, v, &c)
    kan_data::tcoe_faces(m, d, v, &c, face)
    kan_type::rule(m, g, codes::EQUIV, &args)
    kids
    kids.push(mk1(m, tag, aux(v), kid(v, 0)));
    knot::whnf(m, g, cx, it)
    l
    leave(m, e);
    let (a, b) = (written(m, g, cx, kid(v, 1)), written(m, g, cx, kid(v, 2)));
    let (c, p) = (decl::con(d, second(t)), params(m, d, ty));
    let (c, p, j) = (decl::con(d, second(cap)), params(m, d, ty), bvar(m, 0));
    let (d, t) = (
    let (field, marks) = (decl::field(c, 0), decl::com_marks(c));
    let (mut f, mut k) = (
    let (mut kids, mut k) = (buffer(m), 0);
    let (mut kids, mut k) = (buffer(m), 0);
    let (mut l, mut k) = (mk0(m, NIL, 0), len(t));
    let (p, f) = (line(m, z, p), line(m, z, f));
    let (p, f) = (line(m, z, p), line(m, z, f));
    let (p, f) = (params(m, d, ty), indices(m, d, ty));
    let (rt, tube) = (expose(m, rt), applied(m, kid(v, 4), j));
    let (tube, b) = (dim_lam(m, tube), slice(m, TUPLE, 0, cap, 0, len(cap)));
    let (x, mut shared, mut vals) = (kid(v, 0), buffer(m), buffer(m));
    let (x, p, f) = (data::head(ty), params(m, d, ty), indices(m, d, ty));
    let (x, t) = (kid(v, 0), kid(v, len(v) - 1));
    let args = [a, b];
    let c = decl::con(d, 1);
    let c = decl::con(d, second(kid(t, 0)));
    let c = Intro {
    let c = Intro {
    let cap = knot::whnf(m, g, cx, kid(v, 5));
    let clauses = cof::clauses(m, cx, kid(v, 3));
    let con = as_con(m, g, cap);
    let cx = before(m, clause, top(row));
    let cx = before(m, cx, top(v));
    let cx = cof::narrow(cx, marks(ty));
    let cx = cof::narrow(cx, marks(v));
    let d = data::declaration(m, g, aux(x) / PAIR);
    let d = data::declaration_of(m, g, v);
    let d = data::declaration_of(m, g, x);
    let d = eliminated(m, g, x);
    let d = sort_of(m, g, ty);
    let d = sort_of(m, g, ty);
    let d = sort_of(m, g, ty);
    let d = sort_of(m, g, ty);
    let e = Env {
    let face = data::at_kids(m, kid(v, 0), decl::face(row), t, from, len(t));
    let fields = kan_type::record(m, g, inner, top(inner), rt, decl::com_marks(c));
    let found = !is_none(t)
    let from = 1 + decl::np(d) + decl::nf(row);
    let i = dimension(m, z);
    let inner = mk6(m, HCOM, 0, kid(v, 0), kid(v, 1), rt, kid(v, 3), tube, b);
    let it = applied(m, l, i);
    let it = generic(m, g, cx, row, above(top(row), cx));
    let it = later(m, &e, decl::hypothesis(row, j));
    let known = store::get(&m.memo, MEMO_GROUND, cx, v, none(), none());
    let mut f = kid(v, 1 + decl::np(d) + decl::ns(d) + second(kid(t, 0)));
    let mut j = 0;
    let mut k = 0;
    let mut k = 0;
    let mut kids = buffer(m);
    let mut l = expose(m, l);
    let p = inst(m, p, 0, kid(v, 0));
    let rest = before(m, kid(cx, 0), z);
    let row = decl::con(d, second(t));
    let row = knot::opened(m, g, clause, tube);
    let row = path_row(d, kid(v, 0), t);
    let row = path_row(d, v, t);
    let rt = data::at_one(m, kid(data::head(ty), 0), decl::fields_type(c), p);
    let rt = data::at_one(m, kid(data::head(ty), 0), decl::fields_type(c), p);
    let rt = expose(m, rt);
    let t = as_con(m, g, t);
    let t = ground(m, g, cx, cap);
    let t = hcom_ground(m, g, cx, v, ty, cap, clauses);
    let t = if tag(t) == TUPLE {
    let t = knot::whnf(m, g, cx, kid(v, 0));
    let tube = mk1(m, UNCON, 0, tube);
    let ty = generic(m, g, cx, kid(v, 2), z);
    let ty = generic(m, g, cx, kid(v, 2), z);
    let ty = knot::whnf(m, g, cx, kid(v, 2));
    let v = knot::whnf(m, g, cx, v);
    let w = ground_fields(m, g, cx, v);
    let w = native::fold(m, g, w);
    let x = data::head(ty);
    let z = above(top(v), cx);
    let z = above(top(v), cx);
    match tag(t) {
    match tag(v) {
    mk6(
    push_kids(
    push_kids(&mut kids, a, 0, len(a));
    push_kids(&mut shared, v, 1, 1 + decl::ne(d));
    push_kids(&mut vals, v, 1, 1 + decl::np(d));
    shared.push(mk1(m, ELIM, aux(x) / PAIR * PAIR + k, kid(x, 0)));
    slice(m, CON, aux(cap), fields, 0, len(fields))
    slice(m, TUPLE, 0, ty, 1 + decl::np(d), 1 + data::count(ty))
    slice(m, TUPLE, 0, ty, 1, 1 + decl::np(d))
    store::put(&mut m.memo, MEMO_GROUND, cx, v, none(), none(), w);
    store::put(&mut m.memo, MEMO_STAYS, cx, ty, t, none(), t);
    true
    true
    true
    vals.push(finish(m, CASES, 0, shared));
    w
    while j < decl::nf(row) {
    while k < len(clauses) {
    while k < len(t) {
    while k < len(t) {
    while k < len(t) {
    while k < len(v) {
    while k > from {
    while tag(l) == CONS {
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
    } else if decl::is_plain(d) {
    } else if former(ty) == EXT {
    } else if former(ty) == EXT {
    } else if former(ty) == PI {
    } else if former(ty) == PI {
    } else if tag(rest) == TOP && tag(kid(cx, 1)) == HELD {
    } else if tag(t) == FCOE {
    } else if tag(t) == FHCOM {
    } else if tag(v) == PCON1 {
    } else if tubes_match(m, g, clauses, kid(v, 4), con, false) {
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
    };
#[expect(unused_variables)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The eliminator.
// The wire's forms.
//! `coe` and `hcom`: which rule applies. The right sides are in kan_type.rs and kan_data.rs.
//! Composites nest deeply, so the way from `compute` to `hcom_plain` is inlined into one small frame.
/// `cx` without its atoms about the names from `z` on. Under nested tubes a value is met on many faces that it does not name.
/// `Equiv A B`.
/// A DATA1, PCON1, ELIM1 or CON1 as the wire would write it; none if its declaration is open, or a trial is cut short.
/// A head form, with a literal taken apart.
/// A numeral, of a declaration whose successor has one recursive field that is composed by `hcom`.
/// A tuple written out, with what it projects from another taken from there; not a TUPLE if a trial is cut short.
/// E2.
/// G1.
/// If the cap and the tube of a composite in `ty` are the tree `t`, then G1 gives `t` in the end.
/// One step of a COE, HCOM, TCOE, LCOE or UNCON whose ends differ and whose face does not hold; none if it is stuck.
/// One step of an ELIM at just its arguments (one flat APP), the last an FHCOM, an FCOE or a PATHCON at its arguments; else none.
/// The constant of this tag for `v`, and the entries of the tuple.
/// The declaration of a DATA at all its arguments; else none.
/// The declaration of an ELIM or an ELIM1.
/// The head form of a line at the dimension named `z`.
/// The hypothesis for the recursive field `j` of the path constructor `t`, which is of the sort `k`.
/// The kids of `t` from `from` on, as CONS and NIL.
/// The right side of G1.
/// The row of a PATHCON of the declaration that `x` names, at all its arguments.
/// The tree that the cap and the tube are, if that is the composite; else none.
/// The tube under a clause and at a new dimension: as a `ground` tree, or else in head form.
/// The type of an FCOE or a TCOE.
/// The value as a tree of constructors and numerals, or none.
/// The wire's `fcoe`, whose parameters do not move.
/// Under each of the clauses the tube is this `whole` tree, or else has this CON's constructor.
/// What stands in the table under COE.
fn as_con(m: &mut M, g: &G, v: T) -> T {
fn before(m: &mut M, cx: T, z: u64) -> T {
fn coe(m: &mut M, g: &G, cx: T, v: T) -> T {
fn coe_declared(m: &mut M, g: &G, cx: T, v: T, z: u64, ty: T) -> T {
fn elim_path(m: &mut M, d: T, v: T, t: T) -> T {
fn eliminated(m: &mut M, g: &G, x: T) -> T {
fn fields_stay(m: &mut M, g: &G, cx: T, rt: T, marks: T, t: T) -> bool {
fn generic(m: &mut M, g: &G, cx: T, l: T, z: u64) -> T {
fn ground_fields(m: &mut M, g: &G, cx: T, v: T) -> T {
fn hcom(m: &mut M, g: &G, cx: T, v: T) -> T {
fn hcom_con(m: &mut M, g: &G, v: T, d: T, ty: T, cap: T) -> T {
fn hcom_declared(m: &mut M, g: &G, cx: T, v: T, ty: T) -> T {
fn hcom_ground(m: &mut M, g: &G, cx: T, v: T, ty: T, cap: T, clauses: T) -> T {
fn hcom_plain(m: &mut M, g: &G, cx: T, v: T, d: T, ty: T) -> T {
fn hypothesis(m: &mut M, d: T, row: T, v: T, t: T, j: usize, k: u64) -> T {
fn indices(m: &mut M, d: T, ty: T) -> T {
fn is_numeral(d: T, v: T) -> bool {
fn lcoe(m: &mut M, g: &G, cx: T, v: T) -> T {
fn listed(m: &mut M, t: T, from: usize) -> T {
fn method_at_fields(m: &mut M, d: T, row: T, v: T, t: T) -> T {
fn params(m: &mut M, d: T, ty: T) -> T {
fn path_row(d: T, x: T, t: T) -> T {
fn push_list(m: &mut M, out: &mut Vec<T>, l: T) {
fn sort_of(m: &mut M, g: &G, ty: T) -> T {
fn spine(m: &mut M, tag: u8, v: T, a: T) -> Vec<T> {
fn stays_anew(m: &mut M, g: &G, cx: T, ty: T, t: T) -> bool {
fn tcoe(m: &mut M, g: &G, cx: T, v: T) -> T {
fn tcoe_path(m: &mut M, d: T, v: T, t: T) -> T {
fn tcoe_point(m: &mut M, d: T, v: T, t: T) -> T {
fn tube_at(m: &mut M, g: &G, clause: T, tube: T, whole: bool) -> T {
fn tubes_match(m: &mut M, g: &G, clauses: T, tube: T, like: T, whole: bool) -> bool {
fn uncon(m: &mut M, g: &G, cx: T, v: T) -> T {
fn written(m: &mut M, g: &G, cx: T, t: T) -> T {
pub fn compute(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn eliminate(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn equiv_type(m: &mut M, g: &G, a: T, b: T) -> T {
pub fn ground(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn named(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn stays(m: &mut M, g: &G, cx: T, ty: T, t: T) -> bool {
pub fn texts(m: &mut M) -> T {
pub fn type_of(m: &mut M, g: &G, v: T) -> T {
use crate::kan_data::{Intro, second, slice};
use crate::line::*;
use crate::prelude::*;
use crate::{codes, cof, data, decl, kan_data, kan_type, native};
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
