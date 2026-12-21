// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Texts in environments. Nothing here computes: each result denotes the very term that its input does.
//!
//! A value is a closed tree. Any value is a text in an environment (`text`, `enter`); a closure holds the values of just the
//! loose variables of its text, so that equal instances are one word.
use crate::level;
use crate::prelude::*;
use store::{get, listed, listed_at, put};

/// Index 0 is the last of `vals`; the indices past them are those of the closure `base`. `lv`: the levels, or none.
pub struct Env {
    pub vals: Vec<T>,
    pub base: T,
    pub lv: T,
}

#[inline(always)]
pub fn is_closure(v: T) -> bool {
    tag(v) == CLO || tag(v) == WCLO
}

#[inline(always)]
pub fn empty(m: &mut M, lv: T) -> Env {
    Env {
        vals: buffer(m),
        base: none(),
        lv,
    }
}

#[inline(always)]
pub fn enter(m: &mut M, v: T) -> Env {
    if is_closure(v) {
        Env {
            vals: buffer(m),
            base: v,
            lv: kid(v, 1),
        }
    } else {
        empty(m, none())
    }
}

#[inline(always)]
pub fn text(v: T) -> T {
    if is_closure(v) { kid(v, 0) } else { v }
}

/// The tag of the value's text.
#[inline(always)]
pub fn former(v: T) -> u8 {
    tag(text(v))
}

#[inline(always)]
pub fn leave(m: &mut M, e: Env) {
    release(m, e.vals)
}

#[inline(always)]
pub fn bind(e: &mut Env, v: T) {
    e.vals.push(v)
}

#[cold]
#[inline(never)]
fn captured_wide(c: T, i: usize) -> T {
    if aux(c) == 0 {
        return if 2 + i < len(c) {
            kid(c, 2 + i)
        } else {
            none()
        };
    }
    let at = kid(c, 2);
    let mut k = 0;
    while k < len(at) {
        if aux(kid(at, k)) == i as u64 {
            return kid(c, 3 + k);
        }
        k += 1;
    }
    none()
}

#[inline(always)]
pub fn captured(c: T, i: usize) -> T {
    if tag(c) == CLO {
        if i < 64 && (aux(c) >> i) & 1 == 1 {
            kid(c, 2 + (aux(c) & ((1u64 << i) - 1)).count_ones() as usize)
        } else {
            none()
        }
    } else if tag(c) == WCLO {
        captured_wide(c, i)
    } else {
        none()
    }
}

#[inline(always)]
pub fn lookup(e: &Env, i: usize) -> T {
    let n = e.vals.len();
    if i < n {
        e.vals[n - 1 - i]
    } else {
        captured(e.base, i - n)
    }
}

#[inline(always)]
fn levels_for(e: &Env, t: T) -> T {
    if has_params(t) { e.lv } else { none() }
}

fn indices(m: &mut M, t: T) -> T {
    let mut at = buffer(m);
    let mut k = 0;
    while k < listed(t) {
        at.push(mk0(m, NAT, listed_at(t, k) as u64));
        k += 1;
    }
    finish(m, LIST, 0, at)
}

#[inline(never)]
fn close_wide(m: &mut M, e: &Env, t: T, mut kids: Vec<T>) -> T {
    advice::wide_closure(&mut m.adv, t);
    let mut k = 0;
    if listed(t) == 0 {
        while k < loose(t) {
            kids.push(lookup(e, k));
            k += 1;
        }
        finish(m, WCLO, 0, kids)
    } else {
        let at = indices(m, t);
        kids.push(at);
        while k < len(at) {
            kids.push(lookup(e, aux(kid(at, k)) as usize));
            k += 1;
        }
        finish(m, WCLO, 1, kids)
    }
}

/// The closure of a text.
#[inline(never)]
pub fn close(m: &mut M, e: &Env, t: T) -> T {
    let mut kids = buffer(m);
    kids.push(t);
    kids.push(levels_for(e, t));
    if loose(t) > 64 {
        return close_wide(m, e, t, kids);
    }
    let mut rest = mask(t);
    while rest != 0 {
        kids.push(lookup(e, rest.trailing_zeros() as usize));
        rest &= rest - 1;
    }
    finish(m, CLO, mask(t), kids)
}

/// Appends the values of the kids of `t` from `from` up to `to`.
#[inline(always)]
pub fn push_later(m: &mut M, out: &mut Vec<T>, e: &Env, t: T, from: usize, to: usize) {
    let mut i = from;
    while i < to {
        out.push(later(m, e, kid(t, i)));
        i += 1;
    }
}

