// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The type of a neutral.
use crate::prelude::*;
use crate::{cof, data, globals, kan};

/// What is left of the function type `ty` after the kids of `v` from `from` up to `to`; or none.
pub fn along(m: &mut M, g: &G, cx: T, mut ty: T, v: T, mut from: usize, to: usize) -> T {
    while from < to {
        let pi = knot::whnf(m, g, cx, ty);
        if former(pi) != PI {
            return none();
        }
        (ty, from) = along_text(m, pi, v, from, to);
    }
    ty
}

/// The same as far as the Π's text goes on with Πs, and where that is.
fn along_text(m: &mut M, pi: T, v: T, mut from: usize, to: usize) -> (T, usize) {
    let mut e = enter(m, pi);
    let mut t = text(pi);
    while from < to && tag(t) == PI {
        assert!(len(t) == 2);
        bind(&mut e, kid(v, from));
        t = kid(t, 1);
        from += 1;
    }
    let ty = later(m, &e, t);
    leave(m, e);
    (ty, from)
}

/// Of an APP, CASES, PROJ, EAPP or OUTS.
fn of_frame(m: &mut M, g: &G, cx: T, v: T) -> T {
    let below = knot::type_of(m, g, cx, kid(v, 0));
    if is_none(below) {
        return below;
    }
    if tag(v) == APP || tag(v) == CASES {
        return along(m, g, cx, below, v, 1, len(v));
    }
    let ty = knot::whnf(m, g, cx, below);
    if advice::cut(&m.adv) {
