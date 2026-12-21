// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversion. Advice names one move after another, until one shows the sides equal or it has none left.
use crate::conv_base::given;
use crate::conv_rules::*;
use crate::prelude::*;
use crate::{cof, eval, twins};

/// Steps, in the principal first, while advice finds that the head ranks above the other side's.
pub fn descend(m: &mut M, g: &G, cx: T, mut v: T) -> T {
    while eval::waits(m, g, cx, v) && advice::conv::descends(&mut m.adv, g, v) {
        let at = eval::principal_at(g, v);
        if at < len(v) && advice::conv::is_frame(g, v) && eval::waits(m, g, cx, kid(v, at)) {
            let on = knot::descend(m, g, cx, kid(v, at));
            if !same(on, kid(v, at)) {
                v = eval::replay(m, g, cx, v, on);
            }
            if eval::waits(m, g, cx, on) {
                return v;
            }
        } else {
            v = eval::step(m, g, cx, v);
        }
    }
    v
}

fn advance(m: &mut M, g: &G, cx: T, v: T, side: usize) -> T {
    match advice::conv::how_far(&mut m.adv, side) {
        BY_STEP => eval::step(m, g, cx, v),
        BY_DESCENT => knot::descend(m, g, cx, v),
        BY_WHNF => knot::whnf(m, g, cx, v),
        _ => v,
    }
}

/// The sides are computed some way. A neutral that is left behind still tells the type.
fn computed(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let (x, y) = (advance(m, g, cx, a, 0), advance(m, g, cx, b, 1));
    if !advice::conv::moved(&mut m.adv, a, b, x, y) {
        return false;
    }
    let of = told(m, ty, a, b, x, y);
    knot::eq_opened(m, g, cx, of, x, y)
}

#[inline(always)]
fn perform(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, what: u8) -> bool {
    match what {
        MOVE_SPINES => neutrals(m, g, cx, a, b),
        MOVE_HEADS => heads(m, g, cx, a, b),
        MOVE_FIELDS => fields(m, g, cx, ty, a, b),
        MOVE_LINKS => links(m, g, cx, ty, a, b),
        MOVE_ATOMS => atoms(m, cx, a, b),
        MOVE_ETA => {
            let of = made(m, g, cx, ty, a, b);
            !is_none(of) && eta(m, g, cx, of, a, b)
        }
        MOVE_UNIT => {
            let of = made(m, g, cx, ty, a, b);
            !is_none(of) && one_element(m, g, cx, of)
        }
        _ => computed(m, g, cx, ty, a, b),
    }
}

