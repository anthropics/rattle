































































            both.push(dep);
            elim_ty(m, o, shared, k),
            former_ty(m, o, k),
            hs.push(mk0(m, NIL, 0));
            hs.push(var(m, n));
            image(m, w.hs, j),
            image(m, w.xs, j),
            let body = over(m, o, f, h, kid(xs, j), s);
            let motive = image(m, ms, aux(f) as usize - 1);
            let nil = mk0(m, NIL, 0);
            let x = var(m, 0);
            mk1(m, LAM, aux(kid(b, 0)), dep),
            mk1(m, LAM, aux(kid(b, 0)), t),
            mk4(m, SPLIT, aux(kid(b, 4)), phi, t, psi, u),
            mk4(m, SPLIT, aux(kid(b, 4)), phi, t_dep, psi, u_dep),
            ms = after(m, ms, 1);
            n -= 1;
            out.push(hyp_ty(m, o, f, motive, x, s));
            out.push(ind_ty(m, o, f, p, s));
            out.push(ind_ty(m, o, f, p, s));
            out.push(knot::subst(m, o.lv, kid(f, 0), s));
            out.push(knot::subst(m, o.lv, kid(f, 0), s));
            out.push(lams(m, len(kid(f, 0)), body));
            out.push(mk0(m, NIL, 0));
            p = up(m, p, 1);
            return true;
            return true;
            s = after(m, s, 1);
            s = after(m, s, 1);
            s = after(m, s, 1);
            s = cons(m, kid(xs, j), s);
            s = cons(m, kid(xs, j), s);
            s = cons(m, nil, s);
            s = lifted(m, s);
            s = lifted(m, s);
            substs(m, o.lv, kid(b, 1), w.s),
            tuple_type(m, tele),
        (
        (
        (apps(m, x, args), apps(m, h, args))
        (t, t)
        (t, t)
        )
        )
        );
        );
        after(m, hs, n),
        after(m, ms, n),
        after(m, qs, n),
        body = mk1(m, LAM, 0, body);
        both.push(t);
        chain(m, PI, kid(raw, 2), kid(raw, 1)),
        chain(m, PI, kid(raw, 4), nil),
        chain(m, PI, shared, last),
        closed,
        com(m, o, r, s, family, phi, n_dep, cap_dep),
        con_motive(m, o, c, k, ps, ms, xs, rs),
        cons,
        d,
        face_at(m, o, c, rs),
        fields,
        fields,
        hs,
        hs,
        hs: after(m, w.hs, 1),
        i += 1;
        if aux(f) == 0 {
        if aux(f) == 0 {
        if aux(f) == 0 {
        if aux(kid(args, j)) != 0 {
        if aux(kid(fs, j)) == 0 {
        if aux(kid(fs, j)) == 0 {
        if decl::dims(decl::con(d, k)) != 0 {
        if decl::ni(d, k) != 0 {
        image(m, ms, decl::sort(c)),
        index_tele(m, o, k, ps),
        j += 1;
        j += 1;
        j += 1;
        j += 1;
        j += 1;
        j += 1;
        k += 1;
        k += 1;
        k += 1;
        k += 1;
        k += 1;
        k += 1;
        k += 1;
        kappa: mk1(m, UNIV, 0, last),
        kid(c, 0),
        kid(c, 1),
        kid(c, 2),
        kid(c, 3),
        kid(c, 4),
        kid(c, 5),
        kid(raw, 0),
        kid(raw, 0),
        kid(raw, 1),
        kid(raw, 1),
        kid(raw, 2),
        kid(raw, 2),
        kid(raw, 3),
        kid(raw, 3),
        kid(raw, 4),
        knot::subst(m, o.lv, kid(o.d, 1), s),
        last = mk2(m, PI, 0, dim, last);
        let (a, b, c) = (
        let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
        let (ps, ms, qs) = (vars(m, decl::np(o.d), n), nth_var(m, n), nth_var(m, k));
        let (t, dep) = knot::read(m, o, inner, kid(b, 1));
        let (t, dep) = knot::read(m, o, w, kid(args, j));
        let (t, t_dep) = knot::read(m, o, w, kid(b, 1));
        let (u, u_dep) = knot::read(m, o, w, kid(b, 3));
        let (x, h, args) = (
        let dim = mk0(m, DIMT, 0);
        let f = kid(fs, j);
        let f = kid(fs, j);
        let f = kid(fs, j);
        let inner = below(m, w);
        let j = aux(kid(b, 0)) as usize;
        let n = decl::ns(o.d) + k;
        let offset = mk0(m, NAT, 0);
        let p = mk0(m, PARAM, i);
        let phi = knot::subst(m, o.lv, kid(b, 0), w.s);
        let ps = entries(m, decl::np(o.d), 0);
        let ps = vars(m, decl::np(o.d), k);
        let psi = knot::subst(m, o.lv, kid(b, 2), w.s);
        let t = knot::subst(m, o.lv, kid(b, 0), w.s);
        let t = mk0(m, ABORT, 0);
        let tele = index_tele(m, o, k, ps);
        lv,
        method_types(m, o, cons),
        mk4(m, COE, 0, r, s, l, dep),
        mk6(m, FCOE, pair(o, k), o.lv, w.p, r, s, f, t),
        mk6(m, FHCOM, 0, r, s, ty, phi, n, cap),
        motive_types(m, o),
        ms = after(m, ms, 1);
        ms,
        ms: after(m, w.ms, 1),
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        neither(m, has_index(raw), decl::np(raw) != 0),
        neither(m, has_index(raw), has_dimension(raw)),
        nth(m, hs),
        nth_var(m, 0),
        obligation,
        obligation,
        out.push(con_row(m, o, k));
        out.push(method_ty(m, o, kid(cons, k), k, ps, ms, qs));
        out.push(mk2(m, LEVEL, 0, p, offset));
        out.push(mk3(m, LIST, 0, a, b, c));
        out.push(over_family(m, o, k, ps, o.kappa));
        p = up(m, p, 1);
        p = up(m, p, 1);
        p,
        p: tuple(m, ps),
        param_tele(m, o),
        param_tele(m, o),
        params,
        plain,
        qs,
        qs: after(m, w.qs, 1),
        read_con(m, o, w, b)
        read_fcoe(m, o, w, b)
        read_hcom(m, o, w, b)
        return (none(), none(), none());
        return con_motive(m, o, c, k, ps, ms, xs, rs);
        return slice(m, CON, pair(o, k), xs, 0, len(xs));
        s = lifted(m, s);
        s: conss(m, rs, s),
        s: lifted(m, w.s),
        sort_rows(m, o, shared),
        sorts,
        t = mk3(m, EXT, k as u64, t, bot, abort);
        target,
        targets(m, o, c, ps, xs),
        text,
        tuple(m, ps),
        tuple_type(m, params),
        ty,
        ty,
        u,
        up(m, f, 1),
        up(m, motive, 1),
        up(m, r, 1),
        up(m, t, 1),
        up(m, w.p, 1),
        ups(m, ps, n),
        ups(m, xs, n),
        var(m, 0),
        vars(m, decl::nf(c), n),
        vars(m, decl::nf(c), n),
        vars(m, decl::np(o.d), decl::nf(c) + n),
        vars(m, decl::np(o.d), decl::nf(c) + n),
        vars(m, n, 0),
        xs.push(t);
        xs.push(var(m, n));
        xs: after(m, w.xs, 1),
        xs: nth(m, xs),
        }
        }
        }
        }
        }
        }
        }
        }
        } else if all {
        } else {
        } else {
        } else {
        } else {
    (
    (
    (finish(m, LIST, 0, xs), finish(m, LIST, 0, both))
    (finish(m, LIST, 0, xs), finish(m, LIST, 0, hs))
    (intro(m, o, k, w.p, xs, rs), eapps(m, q, rs))
    (u, over_con(m, o, c, a), over_con(m, o, c, sub))
    )
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    ];
    ];
    ];
    advice::tick(&mut m.adv, 64);
    app(m, h, x)
    app(m, motive, t)
    apps(m, x, ys)
    assert!((k as u64) < PAIR);
    assert!(closed(o.lv));
    assert!(len(xs) == len(fs));
    assert!(tag(kid(raw, 1)) == UNIV && len(kid(raw, 3)) == len(kid(raw, 4)));
    assert!(tag(kid(raw, 1)) == UNIV);
    aux(o.d) * PAIR + k as u64
    body
    chain(m, PI, doms, last)
    chain(m, PI, doms, last)
    chain(m, PI, params, t)
    chain(m, PI, params, t)
    chain(m, PI, shared, t)
    chain(m, PI, tele, last)
    chain(m, PI, tele, last)
    chain(m, PI, tele, last)
    exts(m, n, a, phi, u)
    false
    false
    field_tele(m, o, kid(c, 0), p, s)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    if kind == NONE as u64 {
    if len(rs) == 0 {
    if n == 0 {
    if n == 0 {
    knot::avoids(m, id, kid(raw, 2));
    knot::avoids(m, id, kid(raw, 3));
    knot::read(m, o, w, kid(c, 4))
    knot::subst(m, o.lv, decl::face(c), s)
    last
    let (_, u) = boundary(m, o, c, ps, xs, rs, ms, qs, hs);
    let (a, b, c) = (
    let (a, phi) = (con_result(m, o, c, n), face_at(m, o, c, rs));
    let (a, phi, hs) = (
    let (cap, cap_dep) = knot::read(m, o, w, kid(b, 6));
    let (j, s1, n1) = (var(m, 0), up(m, s, 1), up(m, n, 1));
    let (last, ps) = (app(m, motive, x), vars(m, decl::np(o.d), n));
    let (last, tele) = (mk2(m, PI, 0, x, last), index_tele(m, o, k, ps));
    let (lv, last) = (parameters(m, 0, n), parameters(m, n, n + 1));
    let (motive, indices, p) = (
    let (motive, indices, x) = (var(m, n - k + ni), vars(m, ni, 1), var(m, 0));
    let (motive, t) = (apps(m, motive, indices), intro(m, o, k, p, xs, rs));
    let (motive1, p1, r1, z, f1, t1) = (
    let (motive1, r1, z, ty1) = (up(m, motive, 1), up(m, r, 1), var(m, 0), up(m, ty, 1));
    let (n, n_dep) = knot::read(m, o, w, kid(b, 5));
    let (n, ni) = (decl::ns(o.d) + decl::nc(o.d), decl::ni(o.d, k));
    let (np, nf) = (decl::np(o.d), decl::nf(c));
    let (o, id) = (own(m, raw), mk0(m, NAT, aux(raw)));
    let (p, indices) = (tuple(m, ps), targets(m, o, c, ps, xs));
    let (p, indices) = (up(m, p, decl::ni(o.d, k)), vars(m, decl::ni(o.d, k), 0));
    let (p, s) = (tuple(m, ps), env_of(m, ps));
    let (p, s) = (tuple(m, ps), env_of(m, ps));
    let (params, indices, last) = (
    let (params, last) = (param_tele(m, o), crate::level::zero(m));
    let (params, sorts, obligation) = (
    let (phi1, n1, cap1) = (up(m, phi, 1), up(m, n, 1), up(m, cap, 1));
    let (plain, closed) = (
    let (ps, ms, qs) = (ups(m, ps, n), after(m, ms, n), after(m, qs, n));
    let (ps, s) = (vars(m, decl::np(o.d), 0), nth_var(m, 0));
    let (ps, xs) = (
    let (ps, xs) = (entries(m, np, 1), entries(m, nf, 0));
    let (ps, xs, h) = (vars(m, np, nf + 1), vars(m, nf, 1), var(m, 0));
    let (ps, xs, ms, qs, hs) = (
    let (ps, xs, rs, nils) = (
    let (t, dep) = knot::read(m, o, w, kid(b, 4));
    let (t, params) = (over_fields(m, o, c, t), param_tele(m, o));
    let (ty, tele) = (
    let (u, _) = boundary(m, o, c, ps, xs, rs, nils, nils, nils);
    let (u, ty, obligation) = path_texts(m, o, c);
    let (xs, both) = read_arguments(m, o, w, kid(b, 1));
    let (xs, hs) = fields_and_hyps(m, kid(c, 0), n);
    let c = shape::constructor(m, o.d, o.lv, k);
    let cap = mk4(m, COE, 0, r, s, l, b);
    let cons = con_rows(m, o);
    let delta = tuple(m, indices);
    let dim = mk0(m, DIMT, 0);
    let dims = chain(m, CONS, rs, nil);
    let doms = subst_tele(m, o.lv, kid(f, 0), s);
    let doms = subst_tele(m, o.lv, kid(f, 0), s);
    let f = line(m, f);
    let f = mk2(m, THE, 0, ty, f);
    let f = tuple(m, indices);
    let family = app(m, family, filler);
    let family = app(m, motive1, filler);
    let family = apps(m, motive1, indices);
    let family1 = knot::subst(m, none(), family, one);
    let fields = mk2(m, RECTY, 0, kid(raw, 3), tele);
    let fields = tuple_type(m, tele);
    let filler = mk6(m, FCOE, pair(o, k), o.lv, p1, r1, z, f1, t1);
    let filler = mk6(m, FHCOM, 0, r1, z, ty1, phi1, n1, cap1);
    let h = apps(m, h, indices);
    let h = up(m, h, len(kid(f, 0)));
    let hs = hypotheses(m, o, h, kid(c, 0), xs, s);
    let indices = field_indices(m, o, f, s);
    let indices = field_indices(m, o, f, s);
    let indices = substs(m, o.lv, kid(b, 1), inner);
    let indices = substs(m, o.lv, kid(b, 1), w.s);
    let indices = targets(m, o, c, ps, xs);
    let inner = lifted(m, w.s);
    let inner = lifted_by(m, s, len(kid(f, 0)));
    let k = aux(kid(b, 0)) as usize;
    let k = aux(kid(b, 0)) as usize;
    let k = aux(kid(b, 0)) as usize;
    let kids = [
    let kids = [
    let kids = [
    let kind = aux(b);
    let l = line(m, family);
    let l = line(m, family);
    let l1 = line(m, family1);
    let landing = at_dimension(m, o.kappa, l, s);
    let last = con_result(m, o, c, 0);
    let last = method_end(m, o, c, k, ps, ms, qs, xs, hs);
    let last = over(m, o, f, motive, x, s);
    let last = sort_at(m, o, aux(f) as usize - 1, p, indices);
    let motive = apps(m, motive, indices);
    let motive = apps(m, motive, indices);
    let motive = image(m, w.ms, k);
    let motive = image(m, w.ms, k);
    let mut both = buffer(m);
    let mut hs = buffer(m);
    let mut j = 0;
    let mut j = 0;
    let mut j = 0;
    let mut j = 0;
    let mut j = 0;
    let mut j = 0;
    let mut k = 0;
    let mut k = 0;
    let mut k = 0;
    let mut k = 0;
    let mut k = 0;
    let mut k = 0;
    let mut k = 1;
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut s = env_of(m, ps);
    let mut t = mk3(m, EXT, 0, a, phi, u);
    let mut xs = buffer(m);
    let mut xs = buffer(m);
    let n = decl::dims(c);
    let n = decl::dims(c);
    let n = decl::levels(d);
    let n = len(tele);
    let nil = mk0(m, NIL, 0);
    let nil = mk0(m, NIL, 0);
    let one = lifted(m, one);
    let one = shift(m, 1);
    let p = tuple(m, ps);
    let p = up(m, p, len(kid(f, 0)));
    let p = up(m, w.p, 1);
    let phi = knot::subst(m, o.lv, kid(b, 4), w.s);
    let ps = entries(m, np, 0);
    let ps = vars(m, decl::np(o.d), 0);
    let q = apps(m, q, both);
    let q = image(m, w.qs, k);
    let r = knot::subst(m, o.lv, kid(b, 2), w.s);
    let r = knot::subst(m, o.lv, kid(b, 2), w.s);
    let rs = substs(m, o.lv, kid(b, 2), w.s);
    let rs = vars(m, n, 0);
    let s = env_of(m, ps);
    let s = env_of(m, ps);
    let s = env_of(m, rs);
    let s = field_env(m, kid(c, 0), ps, xs, false);
    let s = field_env(m, kid(c, 0), ps, xs, true);
    let s = knot::subst(m, o.lv, kid(b, 3), w.s);
    let s = knot::subst(m, o.lv, kid(b, 3), w.s);
    let s = nth_var(m, 0);
    let shared = env_tele(m, o, cons);
    let sub = mk3(m, SUB, 0, a, phi, u);
    let t = chain(m, PI, indices, last);
    let t = over_dims(m, decl::dims(c), last);
    let t = over_family(m, o, k, ps, last);
    let target = tuple(m, indices);
    let tele = con_tele(m, o, c, ps);
    let tele = con_tele(m, o, c, ps);
    let tele = method_tele(m, o, kid(c, 0), p, ms, s);
    let text = over_fields(m, o, c, last);
    let tube = at_dimension(m, family1, n1, j);
    let tube = line(m, tube);
    let tube = mk4(m, COE, 0, j, s1, l1, tube);
    let ty = mk2(m, PI, 0, dim, family);
    let ty = sort_at(m, o, k, w.p, indices);
    let w = Reading {
    let x = field_applied(m, f, x);
    let x = sort_at(m, o, k, p, indices);
    let x = tuple(m, xs);
    let x = up(m, x, len(kid(f, 0)));
    let x = var(m, i);
    let ys = vars(m, len(kid(f, 0)), 0);
    mk0(m, NAT, if a || b { 0 } else { 1 })
    mk1(m, LAM, DIMT as u64, body)
    mk2(m, APP, 0, f, r)
    mk3(m, DATA1, pair(o, k), o.lv, p, delta)
    mk4(m, PCON1, pair(o, k), o.lv, p, x, dims)
    mk6(m, HCOM, 0, r, s, landing, phi, tube, cap)
    node(m, LIST, aux(c), &kids)
    node(m, LIST, aux(raw), &kids)
    node(m, LIST, aux(raw), &kids)
    Own {
    pub d: T,
    pub hs: T,
    pub kappa: T,
    pub lv: T,
    pub ms: T,
    pub p: T,
    pub qs: T,
    pub s: T,
    pub xs: T,
    push_kids(&mut out, a, 0, len(a));
    push_kids(&mut out, b, 0, len(b));
    push_kids(&mut out, c, 0, len(c));
    Reading {
    s
    s
    sort_at(m, o, decl::sort(c), p, indices)
    subst_tele(m, o.lv, kid(kid(o.d, 3), k), s)
    subst_tele(m, o.lv, kid(o.d, 2), s)
    substs(m, o.lv, kid(c, 1), s)
    substs(m, o.lv, kid(f, 1), inner)
    t
    untuple(m, n, x)
    want(closed(ty), UNBOUND_VARIABLE);
    want(decl::ns(raw) > 0, INVALID_SIGNATURE);
    want(loose(fields) <= decl::np(raw), UNBOUND_VARIABLE);
    while i < to {
    while j < len(args) {
    while j < len(fs) {
    while j < len(fs) {
    while j < len(fs) {
    while j < len(fs) {
    while j < len(fs) {
    while k < decl::nc(d) {
    while k < decl::nc(o.d) {
    while k < decl::ns(d) {
    while k < decl::ns(o.d) {
    while k < decl::ns(o.d) {
    while k < len(cons) {
    while k < n {
    while n > 0 {
    while n > 0 {
    while n > 0 {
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
    } else if kind == BVAR as u64 {
    } else if kind == CON as u64 {
    } else if kind == FCOE as u64 {
    } else if kind == HCOM as u64 {
    } else if kind == LAM as u64 {
    } else if kind == SPLIT as u64 {
    } else {
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
// A constructor `c`, which has the number `k`.
// All fields.
// Boundary terms. Each function gives `toTm` and `dep`. A λ that is applied has its type written, which denotes nothing.
// Copyright 2026 Anthropic PBC
// Recursive fields.
// SPDX-License-Identifier: Apache-2.0
// The sorts.
//! Lists are LIST nodes; `s` is σ, `ms` and `qs` are the motives and the methods, `xs` and `hs` the fields and their hypotheses.
//! What is derived from a declaration: the functions of the proof's rules under their own names, on open texts.
/// 1 if neither holds.
/// `allEnv`, or else `extEnv`, over the parameters.
/// `bdryAt`, `pathConTy` and `conObligation`.
/// `com` along the line whose body is `family`.
/// `exts (n - 1)`.
/// `fieldsOf` and `hypsOf`, at `vars n`.
/// `h ē (x ȳ)`, under the field's domains.
/// `pis (conTele C)`.
/// `pis (familyTele k ps)`.
/// `the ((z : 𝕀) → family) f`, applied.
/// `x ȳ`, under the field's domains.
/// `λ ȳ. h ē (x ȳ)` for each recursive field, and NIL for the others.
/// Binds the fields.
/// The constructor's type, under the parameters, the fields and `n` more variables.
/// The declaration, its own levels, and the motives' universe.
/// The field's indices, under its domains.
/// The first `n` entries of the variable `i`.
/// The level parameters from `i` up to `to`.
/// The motive at the constructor.
/// The row of a data declaration.
/// The row of a record declaration.
/// What a boundary term is read at.
fn at_dimension(m: &mut M, family: T, f: T, r: T) -> T {
fn below(m: &mut M, w: Reading) -> Reading {
fn boundary(m: &mut M, o: Own, c: T, ps: T, xs: T, rs: T, ms: T, qs: T, hs: T) -> (T, T) {
fn com(m: &mut M, o: Own, r: T, s: T, family: T, phi: T, n: T, b: T) -> T {
fn con_motive(m: &mut M, o: Own, c: T, k: usize, ps: T, ms: T, xs: T, rs: T) -> T {
fn con_result(m: &mut M, o: Own, c: T, n: usize) -> T {
fn con_row(m: &mut M, o: Own, k: usize) -> T {
fn con_rows(m: &mut M, o: Own) -> T {
fn con_tele(m: &mut M, o: Own, c: T, ps: T) -> T {
fn elim_ty(m: &mut M, o: Own, shared: T, k: usize) -> T {
fn entries(m: &mut M, n: usize, i: usize) -> T {
fn env_tele(m: &mut M, o: Own, cons: T) -> T {
fn exts(m: &mut M, n: usize, a: T, phi: T, u: T) -> T {
fn face_at(m: &mut M, o: Own, c: T, rs: T) -> T {
fn field_applied(m: &mut M, f: T, x: T) -> T {
fn field_env(m: &mut M, fs: T, ps: T, xs: T, all: bool) -> T {
fn field_indices(m: &mut M, o: Own, f: T, s: T) -> T {
fn field_tele(m: &mut M, o: Own, fs: T, mut p: T, mut s: T) -> T {
fn fields_and_hyps(m: &mut M, fs: T, mut n: usize) -> (T, T) {
fn former_ty(m: &mut M, o: Own, k: usize) -> T {
fn has_dimension(d: T) -> bool {
fn has_index(d: T) -> bool {
fn hyp_ty(m: &mut M, o: Own, f: T, motive: T, x: T, s: T) -> T {
fn hypotheses(m: &mut M, o: Own, h: T, fs: T, xs: T, mut s: T) -> T {
fn ind_ty(m: &mut M, o: Own, f: T, p: T, s: T) -> T {
fn index_tele(m: &mut M, o: Own, k: usize, ps: T) -> T {
fn intro(m: &mut M, o: Own, k: usize, p: T, xs: T, rs: T) -> T {
fn lams(m: &mut M, mut n: usize, mut body: T) -> T {
fn lifted_by(m: &mut M, mut s: T, mut n: usize) -> T {
fn line(m: &mut M, body: T) -> T {
fn method_end(m: &mut M, o: Own, c: T, k: usize, ps: T, ms: T, qs: T, xs: T, hs: T) -> T {
fn method_tele(m: &mut M, o: Own, fs: T, mut p: T, mut ms: T, mut s: T) -> T {
fn method_ty(m: &mut M, o: Own, c: T, k: usize, ps: T, ms: T, qs: T) -> T {
fn method_types(m: &mut M, o: Own, cons: T) -> T {
fn motive_types(m: &mut M, o: Own) -> T {
fn neither(m: &mut M, a: bool, b: bool) -> T {
fn over(m: &mut M, o: Own, f: T, h: T, x: T, s: T) -> T {
fn over_con(m: &mut M, o: Own, c: T, last: T) -> T {
fn over_dims(m: &mut M, mut n: usize, mut last: T) -> T {
fn over_family(m: &mut M, o: Own, k: usize, ps: T, last: T) -> T {
fn over_fields(m: &mut M, o: Own, c: T, last: T) -> T {
fn own(m: &mut M, d: T) -> Own {
fn pair(o: Own, k: usize) -> u64 {
fn param_tele(m: &mut M, o: Own) -> T {
fn parameters(m: &mut M, mut i: u64, to: u64) -> T {
fn path_texts(m: &mut M, o: Own, c: T) -> (T, T, T) {
fn read_arguments(m: &mut M, o: Own, w: Reading, args: T) -> (T, T) {
fn read_con(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
fn read_fcoe(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
fn read_hcom(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
fn sort_at(m: &mut M, o: Own, k: usize, p: T, indices: T) -> T {
fn sort_rows(m: &mut M, o: Own, shared: T) -> T {
fn targets(m: &mut M, o: Own, c: T, ps: T, xs: T) -> T {
pub fn data(m: &mut M, raw: T) -> T {
pub fn read(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
pub fn record(m: &mut M, raw: T) -> T {
pub struct Own {
pub struct Reading {
use crate::open_text::*;
use crate::prelude::*;
use crate::{decl, shape};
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
