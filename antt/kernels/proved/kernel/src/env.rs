






























            assert!(closed(kid(t, 2)));
            base: v,
            base: v,
            k += 1;
            k += 1;
            kid(c, 2 + (aux(c) & ((1u64 << i) - 1)).count_ones() as usize)
            kid(c, 2 + i)
            kids.push(kid(t, 2));
            kids.push(lookup(e, aux(kid(at, k)) as usize));
            kids.push(lookup(e, k));
            later(m, &e, text(v))
            layer(m, &e, text(v))
            level::put_in(m, e.lv, kid(t, 1))
            levels_for(e, kid(t, 0))
            lv: kid(v, 1),
            lv: kid(v, 1),
            none()
            none()
            return kid(c, 3 + k);
            vals: buffer(m),
            vals: Vec::new(),
        any_layer(m, e, t)
        assert!(closed(kid(t, 0)));
        assert!(closed(t));
        at.push(mk0(m, NAT, listed_at(t, k) as u64));
        base: none(),
        base: none(),
        base: none(),
        captured(e.base, i - n)
        captured_wide(c, i)
        close(m, e, t)
        e.vals[n - 1 - i]
        empty(m, none())
        Env {
        finish(m, WCLO, 0, kids)
        finish(m, WCLO, 1, kids)
        i += 1;
        if aux(kid(at, k)) == i as u64 {
        if i < 64 && (aux(c) >> i) & 1 == 1 {
        if k == WCLO && aux(t) != 0 {
        k += 1;
        k += 1;
        kids.push(at);
        kids.push(if is_none(kid(t, 1)) {
        kids.push(kid(t, 0));
        kids.push(kid(t, 0));
        kids.push(level::put_in(m, e.lv, kid(t, 0)));
        kids.push(lookup(e, rest.trailing_zeros() as usize));
        knot::env_value(m, e, t)
        later(m, e, kid(t, 0)),
        later(m, e, kid(t, 0)),
        later(m, e, kid(t, 1)),
        later(m, e, kid(t, 1)),
        later(m, e, kid(t, 2)),
        later(m, e, kid(t, 2)),
        later(m, e, kid(t, 3)),
        layer(m, e, t)
        layer1(m, e, t)
        layer2(m, e, t)
        layer3(m, e, t)
        layer4(m, e, t)
        let at = indices(m, t);
        let e = Env {
        lookup(e, aux(t) as usize)
        lv,
        lv,
        lv,
        none()
        out.push(later(m, e, kid(t, i)));
        rest &= rest - 1;
        return any_layer(m, e, t);
        return close_wide(m, e, t, kids);
        return if 2 + i < len(c) {
        return known;
        return make(m, e, t);
        return t;
        return t;
        v = if former(v) == BVAR {
        vals: buffer(m),
        vals: Vec::new(),
        vals: Vec::new(),
        while k < len(at) {
        while k < loose(t) {
        }
        }
        }
        }
        }
        }
        } else {
        } else {
        } else {
        } else {
        });
        };
        };
        };
    );
    );
    advice::wide_closure(&mut m.adv, t);
    assert!(k != BVAR && k < BINDERS);
    bind(&mut e, a);
    closed_value(m, lv, t)
    e.vals.push(v)
    Env {
    finish(m, CLO, mask(t), kids)
    finish(m, k, aux(t), kids)
    finish(m, LIST, 0, at)
    if !closed(t) {
    if !is_none(known) {
    if aux(c) == 0 {
    if has_params(t) { e.lv } else { none() }
    if i < n {
    if is_closure(t) {
    if is_closure(v) {
    if is_closure(v) { kid(v, 0) } else { v }
    if is_none(lv) && advice::stays(t) {
    if k == FVAR {
    if listed(t) == 0 {
    if loose(t) > 64 {
    if n == 1 {
    if tag(c) == CLO {
    if tag(t) <= WCLO || tag(t) >= STATIC {
    if tag(t) == BVAR {
    if tag(t) >= BINDERS || advice::put_off(t) {
    kids.push(levels_for(e, t));
    kids.push(t);
    later(m, &bare, t)
    leave(m, e);
    leave(m, e);
    let (a, b) = (later(m, e, kid(t, 0)), later(m, e, kid(t, 1)));
    let (a, b, c) = (
    let (a, b, c, d) = (
    let a = later(m, e, kid(t, 0));
    let at = kid(c, 2);
    let bare = Env {
    let bare = Env {
    let e = enter(m, v);
    let from = kids.len();
    let k = tag(t);
    let known = get(&m.memo, MEMO_CLOSED, lv, t, none(), none());
    let lv = levels_for(e, t);
    let mut at = buffer(m);
    let mut e = enter(m, v);
    let mut i = from;
    let mut k = 0;
    let mut k = 0;
    let mut k = 0;
    let mut kids = buffer(m);
    let mut kids = buffer(m);
    let mut rest = mask(t);
    let n = e.vals.len();
    let n = len(t);
    let r = later(m, &e, kid(text(v), i));
    let r = later(m, &e, kid(text(v), i));
    let v = make(m, &bare, t);
    mk1(m, tag(t), aux(t), a)
    mk2(m, tag(t), aux(t), a, b)
    mk3(m, tag(t), aux(t), a, b, c)
    mk4(m, tag(t), aux(t), a, b, c, d)
    none()
    pub base: T,
    pub lv: T,
    pub vals: Vec<T>,
    push_later(m, &mut kids, e, t, from, len(t));
    put(&mut m.memo, MEMO_CLOSED, lv, t, none(), none(), v);
    r
    r
    release(m, e.vals)
    tag(text(v))
    tag(v) == CLO || tag(v) == WCLO
    v
    v
    while i < to {
    while is_closure(v) && former(v) < BINDERS {
    while k < len(at) {
    while k < listed(t) {
    while rest != 0 {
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
    } else if k >= LEVELED {
    } else if k >= STATIC {
    } else if n == 2 {
    } else if n == 3 {
    } else if n == 4 {
    } else if tag(c) == WCLO {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    };
    };
#[cold]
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
#[inline(always)]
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
#[inline(never)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A value is a closed tree. Any value is a text in an environment (`text`, `enter`); a closure holds the values of just the
//! loose variables of its text, so that equal instances are one word.
//! Texts in environments. Nothing here computes: each result denotes the very term that its input does.
/// `later`, of what is no variable.
/// Appends the values of the kids of `t` from `from` up to `to`.
/// Index 0 is the last of `vals`; the indices past them are those of the closure `base`. `lv`: the levels, or none.
/// Kid `i` of a binder, at a value for its variable.
/// Kid `i` of a binder, which is not under its variable.
/// The closure of a text.
/// The same value as a node of its own former; only a binder may stay a closure.
/// The tag of the value's text.
/// The value of a closed text at these levels.
/// The value of a text that is no variable and binds none, with the text's own tag.
/// The value of a text: a small one is built, a large one is a closure.
fn any_layer(m: &mut M, e: &Env, t: T) -> T {
fn captured_wide(c: T, i: usize) -> T {
fn close_wide(m: &mut M, e: &Env, t: T, mut kids: Vec<T>) -> T {
fn closed_value(m: &mut M, lv: T, t: T) -> T {
fn indices(m: &mut M, t: T) -> T {
fn layer1(m: &mut M, e: &Env, t: T) -> T {
fn layer2(m: &mut M, e: &Env, t: T) -> T {
fn layer3(m: &mut M, e: &Env, t: T) -> T {
fn layer4(m: &mut M, e: &Env, t: T) -> T {
fn levels_for(e: &Env, t: T) -> T {
fn make(m: &mut M, e: &Env, t: T) -> T {
pub fn at_levels(m: &mut M, lv: T, t: T) -> T {
pub fn bind(e: &mut Env, v: T) {
pub fn captured(c: T, i: usize) -> T {
pub fn close(m: &mut M, e: &Env, t: T) -> T {
pub fn empty(m: &mut M, lv: T) -> Env {
pub fn enter(m: &mut M, v: T) -> Env {
pub fn expose(m: &mut M, mut v: T) -> T {
pub fn former(v: T) -> u8 {
pub fn inst(m: &mut M, v: T, i: usize, a: T) -> T {
pub fn is_closure(v: T) -> bool {
pub fn later(m: &mut M, e: &Env, t: T) -> T {
pub fn layer(m: &mut M, e: &Env, t: T) -> T {
pub fn leave(m: &mut M, e: Env) {
pub fn lookup(e: &Env, i: usize) -> T {
pub fn part(m: &mut M, v: T, i: usize) -> T {
pub fn push_later(m: &mut M, out: &mut Vec<T>, e: &Env, t: T, from: usize, to: usize) {
pub fn text(v: T) -> T {
pub fn value(m: &mut M, e: &Env, t: T) -> T {
pub struct Env {
use crate::level;
use crate::prelude::*;
use store::{get, listed, listed_at, put};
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
