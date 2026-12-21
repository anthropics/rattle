










                0
                1
                2
            0,
            if k == PI || k == LAMP {
            m,
            of: p.of,
            p,
            q,
            return false;
            text: t,
            under,
            } else if k == LET {
            } else {
            },
        !has_params(p.text) || same(levels(p.of), levels(q.of))
        (aux(p.text) as usize) < p.under && (aux(p.text) as usize) < q.under
        )
        false
        false
        fronts(m, p, q) && kids(m, p, q, 1, len(p.text))
        i += 1;
        if !at_sight(&x, &y) && !knot::twin_nodes(m, &x, &y) {
        kids(
        kids(m, p, q, 0, len(p.text))
        let (x, y) = (down(p, i, more), down(q, i, more));
        let more = if i < bound { 0 } else { 1 };
        of: v,
        Place {
        return same(kid(p.text, 0), kid(q.text, 0));
        same(p.of, q.of) && p.under == q.under
        start(captured(p.of, aux(t) as usize - under))
        start(t)
        text: text(v),
        under: 0,
        }
        }
    advice::conv::may_be_twins(&mut m.adv, a) && knot::twin_nodes(m, &start(a), &start(b))
    if !one_former(p.text, q.text) || advice::conv::tired(&mut m.adv) {
    if !same(p.text, q.text) {
    if is_closure(v) { kid(v, 1) } else { none() }
    if tag(p.text) < LEVELED {
    if tag(t) == BVAR && aux(t) as usize >= under {
    let (t, under) = (kid(p.text, i), p.under + more);
    let a = level::put_in(m, levels(p.of), kid(p.text, 0));
    let k = tag(p.text);
    Place {
    pub of: T,
    pub text: T,
    pub under: usize,
    same(a, level::put_in(m, levels(q.of), kid(q.text, 0)))
    tag(a) == tag(b) && tag(a) > WCLO && aux(a) == aux(b) && len(a) == len(b)
    true
    while i < len(p.text) {
    }
    }
    }
    }
    }
    }
    } else if closed(p.text) {
    } else if k >= BINDERS {
    } else if k >= STATIC {
    } else if tag(p.text) == BVAR {
    } else if under == 0 && !is_closure(p.of) {
    } else {
    } else {
    } else {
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
//! Two values that spell one term, found with no node made: their closures may be cut in other places.
/// A text inside the value `of`, under so many of its binders.
/// Kid `i`, which is under `more` binders more; or the value that it stands for.
/// The kids from `i` on; those from `bound` on are under a binder.
fn at_sight(p: &Place, q: &Place) -> bool {
fn down(p: &Place, i: usize, more: usize) -> Place {
fn fronts(m: &mut M, p: &Place, q: &Place) -> bool {
fn kids(m: &mut M, p: &Place, q: &Place, mut i: usize, bound: usize) -> bool {
fn levels(v: T) -> T {
fn one_former(a: T, b: T) -> bool {
fn start(v: T) -> Place {
pub fn nodes(m: &mut M, p: &Place, q: &Place) -> bool {
pub fn values(m: &mut M, a: T, b: T) -> bool {
pub struct Place {
use crate::level;
use crate::prelude::*;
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
