




























            break;
            i -= 1;
            n += aux(kid(s, 0)) as usize;
        0
        1
        2
        a
        assert!(aux(s) >= 3);
        assert!(k > LEVEL);
        assert!(n <= len(t));
        e = mk2(m, EAPP, (len(rs) - 1 - i) as u64, e, kid(rs, i));
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        i -= 1;
        if aux(s) == 2 {
        kid(a, i)
        kids.push(kid(t, 0));
        kids.push(level::put_in(m, lv, kid(t, 0)));
        last = mk2(m, k, 0, kid(xs, i), last);
        let inner = lifted(m, s);
        let n = outside(k);
        mk0(m, NIL, 0)
        n -= 1;
        out.push(knot::subst(m, lv, kid(t, i), s));
        out.push(knot::subst(m, lv, kid(tele, i), s));
        out.push(mk1(m, PROJ, i as u64, t));
        out.push(var(m, below + n));
        push_substs(m, &mut kids, lv, t, inner, n, len(t));
        push_substs(m, &mut kids, lv, t, s, 0, len(t));
        push_substs(m, &mut kids, lv, t, s, 0, n);
        push_substs(m, &mut kids, lv, t, s, 1, len(t));
        push_substs(m, &mut kids, lv, t, s, 1, len(t));
        return f;
        return image(m, s, aux(t) as usize);
        return known;
        return t;
        s = cons(m, kid(vs, i), s);
        s = kid(s, 1);
        s = lifted(m, s);
        var(m, aux(a) as usize - 1 - i)
        var(m, i + aux(a) as usize)
        }
        } else if aux(s) == 1 && i > 0 {
        } else {
    advice::tick(&mut m.adv, i as u64 / 8);
    advice::tick(&mut m.adv, len(t) as u64);
    advice::tick(&mut m.adv, len(xs) as u64);
    advice::tick(&mut m.adv, n as u64);
    assert!(closed(lv));
    cons(m, x, rest)
    conss(m, vs, s)
    e
    finish(m, APP, 0, kids)
    finish(m, k, a, kids)
    finish(m, k, aux(t), kids)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    if !is_none(known) {
    if aux(s) == 0 {
    if closed(t) && (is_none(lv) || !has_params(t)) {
    if k == PI || k == LAMP {
    if k >= BINDERS {
    if len(xs) == 0 {
    if n == 0 { t } else { up(m, t, n) }
    if tag(t) == BVAR {
    kids.push(f);
    knot::subst(m, none(), t, s)
    last
    let a = kid(s, 0);
    let k = tag(t);
    let known = get(&m.memo, MEMO_SUBST, lv, t, s, none());
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut i = from;
    let mut i = len(xs);
    let mut kids = buffer(m);
    let mut kids = buffer(m);
    let mut kids = buffer(m);
    let mut n = 0;
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut out = buffer(m);
    let n = number(m, n);
    let n = number(m, n);
    let n = number(m, n);
    let nil = mk0(m, NIL, 0);
    let r = subst_node(m, lv, t, s);
    let rest = after(m, s, 1);
    let s = nth_var(m, 0);
    let s = shift(m, n);
    let s = shift(m, n);
    let t = chain(m, PI, tele, nil);
    let t = image_at_end(m, s, i);
    let x = var(m, 0);
    loop {
    mk0(m, BVAR, i as u64)
    mk0(m, NAT, n as u64)
    mk1(m, LIST, 0, n)
    mk1(m, LIST, 3, vs)
    mk1(m, LIST, 4, n)
    mk1(m, TUPLETY, len(tele) as u64, t)
    mk2(m, LIST, 1, a, s)
    mk2(m, LIST, 2, n, s)
    push_kids(&mut kids, t, from, to);
    push_kids(&mut kids, xs, 0, len(xs));
    push_substs(m, &mut out, lv, ts, s, 0, len(ts));
    put(&mut m.memo, MEMO_SUBST, lv, t, s, none(), r);
    r
    s
    slice(m, TUPLE, 0, xs, 0, len(xs))
    substs(m, none(), ts, s)
    while i < len(rs) {
    while i < len(tele) {
    while i < len(vs) {
    while i < n {
    while i < to {
    while i > 0 {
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
    } else if aux(s) == 1 && i == 0 {
    } else if aux(s) == 3 && i < len(a) {
    } else if aux(s) == 4 && i < aux(a) as usize {
    } else if k == LET {
    } else if k >= LEVELED {
    } else if k >= STATIC {
    } else {
    } else {
    } else {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Substitution into open texts, carried out at once. A substitution is a LIST node, whose aux says how it was made.
/// `a ∷ σ`.
/// `conss vs σ`.
/// `k x₀ (k x₁ … last)`, for PI or CONS.
/// `n` variables in a row, the outermost first, the last with the index `below`.
/// `nth (vars n)`; with 0, NIL for all.
/// `nth vs`.
/// `shiftN n`.
/// `Subst.env vs`.
/// `substTele`.
/// `σ i`.
/// `σ ⨟ shiftN n`.
/// A text with no closure and no free variable, at the levels `lv` (or none), with the substitution made.
/// Appends the kids of `t` from `from` up to `to`, with the substitution made.
/// The first `n` entries of a tuple.
/// The kids of a binder that are not under its variable.
/// The node with the kids of `t` from `from` up to `to`.
/// The same of each text of a LIST.
/// The text under `n` more variables.
fn image_at_end(m: &mut M, s: T, i: usize) -> T {
fn outside(k: u8) -> usize {
fn push_substs(m: &mut M, out: &mut Vec<T>, lv: T, t: T, s: T, from: usize, to: usize) {
fn subst_node(m: &mut M, lv: T, t: T, s: T) -> T {
pub fn after(m: &mut M, s: T, n: usize) -> T {
pub fn apps(m: &mut M, f: T, xs: T) -> T {
pub fn chain(m: &mut M, k: u8, xs: T, mut last: T) -> T {
pub fn cons(m: &mut M, a: T, s: T) -> T {
pub fn conss(m: &mut M, vs: T, mut s: T) -> T {
pub fn eapps(m: &mut M, mut e: T, rs: T) -> T {
pub fn env_of(m: &mut M, vs: T) -> T {
pub fn image(m: &mut M, mut s: T, mut i: usize) -> T {
pub fn lifted(m: &mut M, s: T) -> T {
pub fn nth(m: &mut M, vs: T) -> T {
pub fn nth_var(m: &mut M, n: usize) -> T {
pub fn number(m: &mut M, n: usize) -> T {
pub fn shift(m: &mut M, n: usize) -> T {
pub fn slice(m: &mut M, k: u8, a: u64, t: T, from: usize, to: usize) -> T {
pub fn subst(m: &mut M, lv: T, t: T, s: T) -> T {
pub fn subst_tele(m: &mut M, lv: T, tele: T, mut s: T) -> T {
pub fn substs(m: &mut M, lv: T, ts: T, s: T) -> T {
pub fn tuple(m: &mut M, xs: T) -> T {
pub fn tuple_type(m: &mut M, tele: T) -> T {
pub fn untuple(m: &mut M, n: usize, t: T) -> T {
pub fn up(m: &mut M, t: T, n: usize) -> T {
pub fn ups(m: &mut M, ts: T, n: usize) -> T {
pub fn var(m: &mut M, i: usize) -> T {
pub fn vars(m: &mut M, mut n: usize, below: usize) -> T {
use crate::level;
use crate::prelude::*;
use store::{get, put};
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
