// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stack of arguments, and the eliminator at a point constructor.
use crate::prelude::*;
use crate::{decl, globals};

#[inline(always)]
pub fn pop(s: &mut Vec<T>) -> T {
    let n = s.len() - 1;
    let v = s[n];
    s.truncate(n);
    v
}

#[inline(always)]
pub fn replace(s: &mut Vec<T>, at: usize, v: T) {
    s[at] = v;
}

/// Pushes the kids of `v` from `from` on, so that the first is on top.
#[inline(always)]
pub fn push_back(s: &mut Vec<T>, v: T, from: usize) {
    let mut i = len(v);
    while i > from {
        i -= 1;
        s.push(kid(v, i));
    }
}

/// Appends the first `n` arguments.
#[inline(always)]
pub fn push_top(out: &mut Vec<T>, s: &Vec<T>, n: usize) {
    let mut i = 0;
    while i < n {
        i += 1;
        out.push(s[s.len() - i]);
    }
}

/// The APP or CASES of `f` at the first `n` arguments.
pub fn spine(m: &mut M, k: u8, f: T, s: &Vec<T>, n: usize) -> T {
    let mut kids = buffer(m);
    kids.push(f);
    push_top(&mut kids, s, n);
    finish(m, k, 0, kids)
}

fn place(labels: T, label: u64) -> usize {
    let mut k = 0;
    while aux(kid(labels, k)) != label {
        k += 1;
    }
    k
}

/// The field of a record that is written out, else the projection.
#[inline(always)]
pub fn project(m: &mut M, r: T, label: u64) -> (T, bool) {
    if tag(r) == REC {
        (kid(r, 1 + place(kid(r, 0), label)), false)
    } else if tag(r) == TUPLE {
        (kid(r, label as usize), false)
    } else {
        (mk1(m, PROJ, label, r), true)
    }
}

/// The node with `p` for its kid `at`.
pub fn with_kid(m: &mut M, v: T, at: usize, p: T) -> T {
    if same(kid(v, at), p) {
        return v;
    }
    let mut kids = buffer(m);
    push_kids(&mut kids, v, 0, at);
    kids.push(p);
    push_kids(&mut kids, v, at + 1, len(v));
    finish(m, tag(v), aux(v), kids)
}

/// The rule of the recursive field `j` at the parameters, the fields and the eliminator of its sort.
fn hypothesis(m: &mut M, d: T, c: T, cases: T, con: T, j: usize) -> T {
    let all = expose(m, cases);
    let elim = kid(all, 0);
    assert!(
        tag(all) == CASES && tag(elim) == ELIM && !is_none(kid(elim, 0)) && len(kid(elim, 0)) > 0
    );
    let other = aux(elim) / PAIR * PAIR + (aux(decl::field(c, j)) - 1);
    assert!(aux(decl::field(c, j)) <= PAIR);
    let f = if other == aux(elim) {
        cases
    } else {
