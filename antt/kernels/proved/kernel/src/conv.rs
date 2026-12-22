










                return v;
                v = eval::replay(m, g, cx, v, on);
            !is_none(of) && eta(m, g, cx, of, a, b)
            !is_none(of) && one_element(m, g, cx, of)
            if !same(on, kid(v, at)) {
            if eval::waits(m, g, cx, on) {
            let of = made(m, g, cx, ty, a, b);
            let of = made(m, g, cx, ty, a, b);
            let on = knot::descend(m, g, cx, kid(v, at));
            return true;
            v = eval::step(m, g, cx, v);
            }
            }
        _ => computed(m, g, cx, ty, a, b),
        _ => v,
        BY_DESCENT => knot::descend(m, g, cx, v),
        BY_STEP => eval::step(m, g, cx, v),
        BY_WHNF => knot::whnf(m, g, cx, v),
        if at < len(v) && advice::conv::is_frame(g, v) && eval::waits(m, g, cx, kid(v, at)) {
        if perform(m, g, cx, ty, a, b, what) {
        let at = eval::principal_at(g, v);
        MOVE_ATOMS => atoms(m, cx, a, b),
        MOVE_ETA => {
        MOVE_FIELDS => fields(m, g, cx, ty, a, b),
        MOVE_HEADS => heads(m, g, cx, a, b),
        MOVE_LINKS => links(m, g, cx, ty, a, b),
        MOVE_SPINES => neutrals(m, g, cx, a, b),
        MOVE_UNIT => {
        none()
        return false;
        return true;
        return true;
        return true;
        return true;
        store::put(&mut m.memo, MEMO_EQUAL, cx, a, b, ty, a);
        ty
        what = advice::conv::next(&mut m.adv, g, cx, a, b);
        }
        }
        }
        }
        } else {
    advice::conv::enter(&mut m.adv);
    advice::conv::leave(&mut m.adv);
    false
    if !advice::conv::moved(&mut m.adv, a, b, x, y) {
    if !is_none(store::get(&m.memo, MEMO_EQUAL, cx, a, b, ty)) {
    if advice::conv::end(&mut m.adv, yes) && yes {
    if same(a, b) {
    if same(a, b) {
    if twins::values(m, a, b) {
    knot::eq_opened(m, g, cx, of, x, y)
    knot::eq_opened(m, g, cx, ty, x, y)
    let (p, q) = (eval::waits(m, g, cx, a), eval::waits(m, g, cx, b));
    let (x, y) = (advance(m, g, cx, a, 0), advance(m, g, cx, b, 1));
    let (x, y) = (knot::opened(m, g, cx, a), knot::opened(m, g, cx, b));
    let cx = cof::narrow(cx, marks(ty) | marks(a) | marks(b));
    let mut what = advice::conv::begin(&mut m.adv, &m.memo, g, cx, ty, a, b, p, q);
    let of = told(m, ty, a, b, x, y);
    let ty = if advice::conv::keeps_type(ty, a, b) {
    let yes = eq(m, g, cx, ty, a, b);
    let yes = search(m, g, cx, ty, a, b);
    match advice::conv::how_far(&mut m.adv, side) {
    match what {
    same(a, b) || outermost(m, g, cx, given(ty), a, b)
    same(a, b) || outermost(m, g, cx, none(), a, b)
    v
    while eval::waits(m, g, cx, v) && advice::conv::descends(&mut m.adv, g, v) {
    while what != MOVE_NONE {
    yes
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
    } else {
    };
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Conversion. Advice names one move after another, until one shows the sides equal or it has none left.
/// `eq`, of sides that have been opened.
/// Steps, in the principal first, while advice finds that the head ranks above the other side's.
/// The sides are computed some way. A neutral that is left behind still tells the type.
/// Two elements of `ty`.
/// Two terms of one type, of which `ty` tells as conv_base.rs says.
/// Two types, pretypes or binder sorts.
fn advance(m: &mut M, g: &G, cx: T, v: T, side: usize) -> T {
fn computed(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
fn outermost(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
fn perform(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, what: u8) -> bool {
fn search(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn conv(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn conv_ty(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn descend(m: &mut M, g: &G, cx: T, mut v: T) -> T {
pub fn eq(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn eq_opened(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
use crate::conv_base::given;
use crate::conv_rules::*;
use crate::prelude::*;
use crate::{cof, eval, twins};
}
}
}
}
}
}
}
}
}
}
