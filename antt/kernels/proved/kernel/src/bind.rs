// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bindings are checked: the item has to satisfy laws.rs, with every seal open.
use crate::prelude::*;
use crate::{check, cof, data, globals, laws, level, native};

/// The item that is to be bound, as a constant, and the sorts that it leads to; `n` stands in for one that it does not.
pub struct Site {
    pub cx: T,
    pub root: T,
    pub op: u64,
    pub n: T,
    pub o: T,
    pub c: T,
    pub t: T,
}

/// A part of a text, or of the item that it names; or none.
fn next_to(m: &mut M, g: &G, cx: T, t: T, k: usize) -> T {
    if tag(t) == DEF {
        if k == 0 {
            globals::type_text(m, g, t)
        } else {
            globals::body_text(m, g, cx, t)
        }
    } else if tag(t) == DATA {
        assert!(closed(t) && aux(t) % PAIR == 0 && k < 2);
        data::con_type(m, g, t, aux(t) + k as u64)
    } else {
        assert!(
            tag(t) != FVAR && (tag(t) < STATIC || tag(t) >= BINDERS) && (k == 0 || !is_closure(t))
        );
        kid(t, k)
    }
}

/// Texts that the item leads to. Whatever table has the item has all that they name.
fn explore(m: &mut M, g: &G, cx: T, root: T) -> Vec<T> {
    let mut near = Vec::new();
    near.push(root);
    while advice::native::explores(&mut m.adv, g, &near) {
        let t = next_to(
            m,
            g,
            cx,
            near[advice::native::source(&m.adv)],
            advice::native::way(&m.adv),
        );
        assert!(!is_none(t));
        near.push(t);
    }
    near
}

fn pick(m: &mut M, g: &G, near: &Vec<T>, ch: u8) -> T {
    let t = near[advice::native::pick(&m.adv, g, near, ch)];
    assert!(closed(t) && top(t) == 0);
    t
}

fn pick_sort(m: &mut M, g: &G, near: &Vec<T>, ch: u8) -> T {
    let t = pick(m, g, near, ch);
    want(
        tag(t) == DATA && aux(t) % PAIR == 0 && len(kid(t, 0)) == 0,
        INVALID_SIGNATURE,
    );
    t
}

fn sort_at(m: &mut M, s: &Site, k: u64) -> T {
    match k {
        1 => s.n,
        2 => s.o,
        3 => s.c,
        4 => s.t,
        5 => level::zero(m),
        6 => mk2(m, PI, 0, s.n, s.n),
        7 => {
            let rest = mk2(m, PI, 0, s.n, s.n);
            mk2(m, PI, 0, s.n, rest)
        }
        _ => panic!(),
    }
}

fn type_at(m: &mut M, s: &Site, code: u64) -> T {
    let a = sort_at(m, s, code % 10);
    if code < 10 {
        return a;
    }
    let b = type_at(m, s, code / 10);
    mk2(m, PI, 0, a, b)
}

fn two_fields(m: &mut M, con: u64) -> T {
    let a = mk0(m, BVAR, 1);
    let b = mk0(m, BVAR, 0);
    mk2(m, CON, con, a, b)
}

fn two_lams(m: &mut M, body: T) -> T {
    let inner = mk1(m, LAM, 0, body);
    mk1(m, LAM, 0, inner)
}

fn constructor(m: &mut M, s: &Site, code: u64, k: u64) -> T {
    match code {
        1 => mk0(m, CON, aux(s.n)),
        2 => mk0(m, CON, aux(s.o) + k),
        4 => mk0(m, CON, aux(s.t)),
        11 => {
            let x = mk0(m, BVAR, 0);
            let body = mk1(m, CON, aux(s.n) + 1, x);
            mk1(m, LAM, 0, body)
        }
        443 => {
            let body = two_fields(m, aux(s.t) + 1);
            two_lams(m, body)
        }
        _ => panic!(),
    }
}

fn earlier(m: &mut M, g: &G, s: &Site, near: &Vec<T>, ch: u8, op: u64) -> T {
    let c = pick(m, g, near, ch);
    let bound = native::binding(g, c);
    want(bound % 32 == op, INVALID_SIGNATURE);
    if op == 6 || op == 20 {
        want(bound / 32 * PAIR == aux(s.o), INVALID_SIGNATURE);
    }
    c
}

fn equal(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) {
    let ty = at_levels(m, none(), ty);
    let a = at_levels(m, none(), a);
    let b = at_levels(m, none(), b);
    want(knot::conv(m, g, cx, ty, a, b), INVALID_SIGNATURE);
}

fn itself(m: &mut M, g: &G, s: &Site, ty: T) -> T {
    let own = knot::type_of(m, g, s.cx, s.root);
    assert!(!is_none(own));
    want(knot::conv_ty(m, g, s.cx, own, ty), INVALID_SIGNATURE);
    s.root
}

/// What a letter stands for, which has the letter's type.
fn meaning(m: &mut M, g: &G, s: &Site, near: &Vec<T>, ch: u8) -> T {
    let (kind, code, n) = laws::letter(ch);
    let ty = type_at(m, s, code);
    check::is_type(m, g, s.cx, ty);
    let t = match kind {
        0 => return fvar(m, ch as u64, ty),
        1 => mk0(m, NAT, n),
        2 => constructor(m, s, code, n),
        3 => {
            if n == s.op {
                itself(m, g, s, ty)
            } else {
                earlier(m, g, s, near, ch, n)
