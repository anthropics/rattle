














                hypothesis(m, d, c, cases, con, j)
                mk2(m, APP, 0, cases, kid(con, j))
            assert!(tag(t) == LAM && mask(kid(t, 0)) & 1 == 0);
            bind(e, none());
            let h = if own {
            let own = aux(field) == aux(c) + 1 && decl::is_simple(field);
            s.push(h);
            t = kid(t, 0);
            } else {
            };
        (kid(r, 1 + place(kid(r, 0), label)), false)
        (kid(r, label as usize), false)
        (mk1(m, PROJ, label, r), true)
        assert!(tag(t) == LAM);
        base: none(),
        bind(e, kid(con, j));
        cases
        cases
        finish(m, CASES, 0, kids)
        i += 1;
        i -= 1;
        if aux(decl::field(c, j)) != 0 {
        if aux(field) != 0 {
        j += 1;
        j -= 1;
        k += 1;
        kids.push(mk1(m, ELIM, other, kid(elim, 0)));
        later(m, e, t)
        let field = decl::field(c, j);
        let mut kids = buffer(m);
        lv: kid(elim, 0),
        out.push(s[s.len() - i]);
        push_kids(&mut kids, all, 1, len(all));
        return bind_fields(e, method, c, con);
        return v;
        s.push(kid(con, j));
        s.push(kid(v, i));
        t = kid(t, 0);
        tag(all) == CASES && tag(elim) == ELIM && !is_none(kid(elim, 0)) && len(kid(elim, 0)) > 0
        vals,
        }
        }
    );
    advice::eval::iota(&mut m.adv, con);
    assert!(
    assert!(!is_none(d) && len(kid(kid(t, 0), 0)) as u64 == decl::levels(d) + 1 && aux(c) < PAIR);
    assert!(aux(decl::field(c, j)) <= PAIR);
    assert!(len(t) == 1 + decl::ne(d) && len(con) == decl::nf(c));
    assert!(tag(con) == CON && aux(kid(t, 0)) == aux(con) / PAIR * PAIR + aux(c));
    assert!(tag(kid(t, 0)) == ELIM);
    decl::ni(declaration(g, t), (aux(kid(t, 0)) % PAIR) as usize)
    finish(m, k, 0, kids)
    finish(m, tag(v), aux(v), kids)
    globals::find(g, DATA, aux(kid(t, 0)) / PAIR)
    if advice::eval::in_place(method, c) {
    if same(kid(v, at), p) {
    if tag(r) == REC {
    k
    kids.push(f);
    kids.push(p);
    leave(m, e);
    let (d, at) = (declaration(g, t), (aux(con) % PAIR) as usize);
    let all = expose(m, cases);
    let c = decl::con(d, at);
    let e = Env {
    let elim = kid(all, 0);
    let f = if is_none(cases) {
    let f = if other == aux(elim) {
    let method = kid(t, len(t) - decl::nc(d) + at);
    let mut i = 0;
    let mut i = len(v);
    let mut j = 0;
    let mut j = len(con);
    let mut k = 0;
    let mut kids = buffer(m);
    let mut kids = buffer(m);
    let mut vals = buffer(m);
    let n = s.len() - 1;
    let other = aux(elim) / PAIR * PAIR + (aux(decl::field(c, j)) - 1);
    let r = later(m, &e, decl::hypothesis(c, j));
    let v = s[n];
    method
    push_fields(m, d, c, f, con, s);
    push_kids(&mut kids, v, 0, at);
    push_kids(&mut kids, v, at + 1, len(v));
    push_kids(&mut vals, all, 1, 1 + decl::np(d));
    push_kids(&mut vals, con, 0, len(con));
    push_top(&mut kids, s, n);
    r
    s.truncate(n);
    s.truncate(s.len() - 1 - decl::ni(d, decl::sort(c)));
    s[at] = v;
    t
    v
    vals.push(f);
    while aux(kid(labels, k)) != label {
    while i < n {
    while i > from {
    while j < len(con) {
    while j > 0 {
    }
    }
    }
    }
    }
    }
    }
    }
    } else if tag(r) == TUPLE {
    } else {
    } else {
    } else {
    };
    };
    };
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The stack of arguments, and the eliminator at a point constructor.
/// Appends the first `n` arguments.
/// Pushes the fields, each recursive one over its hypothesis.
/// Pushes the kids of `v` from `from` on, so that the first is on top.
/// The APP or CASES of `f` at the first `n` arguments.
/// The body of a method whose λs take the fields and name no hypothesis.
/// The CASES text `t`, whose value is `cases` if that has been made, at its indices and the constructor `con`: the text that goes on.
/// The declaration of a CASES text.
/// The field of a record that is written out, else the projection.
/// The node with `p` for its kid `at`.
/// The rule of the recursive field `j` at the parameters, the fields and the eliminator of its sort.
fn bind_fields(e: &mut Env, mut t: T, c: T, con: T) -> T {
fn hypothesis(m: &mut M, d: T, c: T, cases: T, con: T, j: usize) -> T {
fn place(labels: T, label: u64) -> usize {
fn push_fields(m: &mut M, d: T, c: T, cases: T, con: T, s: &mut Vec<T>) {
pub fn declaration(g: &G, t: T) -> T {
pub fn indices(g: &G, t: T) -> usize {
pub fn iota(m: &mut M, g: &G, e: &mut Env, t: T, cases: T, con: T, s: &mut Vec<T>) -> T {
pub fn pop(s: &mut Vec<T>) -> T {
pub fn project(m: &mut M, r: T, label: u64) -> (T, bool) {
pub fn push_back(s: &mut Vec<T>, v: T, from: usize) {
pub fn push_top(out: &mut Vec<T>, s: &Vec<T>, n: usize) {
pub fn replace(s: &mut Vec<T>, at: usize, v: T) {
pub fn spine(m: &mut M, k: u8, f: T, s: &Vec<T>, n: usize) -> T {
pub fn with_kid(m: &mut M, v: T, at: usize, p: T) -> T {
use crate::prelude::*;
use crate::{decl, globals};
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
