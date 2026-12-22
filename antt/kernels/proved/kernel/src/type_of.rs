





            return none();
        (ty, from) = along_text(m, pi, v, from, to);
        _ => none(),
        APP | CASES | PROJ | EAPP | OUTS => of_frame(m, g, cx, v),
        assert!(len(t) == 2);
        bind(&mut e, kid(v, from));
        COE | LCOE => app(m, kid(v, 2), kid(v, 1)),
        data::field_type(m, g, cx, ty, kid(v, 0), aux(v))
        FCOE | TCOE => kan::type_of(m, g, v),
        from += 1;
        HCOM | FHCOM | VPROJ | CAP => kid(v, 2),
        if former(pi) != PI {
        inst(m, ty, 0, kid(v, 1))
        kid(ty, 0)
        let pi = knot::whnf(m, g, cx, ty);
        let ty = globals::type_text(m, g, v);
        none()
        none()
        return along(m, g, cx, below, v, 1, len(v));
        return at_levels(m, kid(v, 0), ty);
        return below;
        return kid(v, 0);
        return known;
        store::put(&mut m.memo, MEMO_TYPE, cx, v, none(), none(), ty);
        t = kid(t, 1);
        }
    (ty, from)
    advice::tick(&mut m.adv, 1);
    if !is_none(known) {
    if !is_none(ty) {
    if advice::cut(&m.adv) {
    if DEF <= k && k <= ELIM {
    if is_none(below) {
    if tag(v) == APP || tag(v) == CASES {
    if tag(v) == FVAR {
    leave(m, e);
    let below = knot::type_of(m, g, cx, kid(v, 0));
    let cx = cof::narrow(cx, marks(v));
    let k = tag(v);
    let known = store::get(&m.memo, MEMO_TYPE, cx, v, none(), none());
    let mut e = enter(m, pi);
    let mut t = text(pi);
    let ty = anew(m, g, cx, w);
    let ty = knot::whnf(m, g, cx, below);
    let ty = later(m, &e, t);
    let w = expose(m, v);
    match k {
    ty
    ty
    while from < to && tag(t) == PI {
    while from < to {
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
    } else if tag(v) == EAPP && former(ty) == EXT {
    } else if tag(v) == OUTS && tag(ty) == SUB {
    } else if tag(v) == PROJ {
    } else {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The type of a neutral.
/// Of an APP, CASES, PROJ, EAPP or OUTS.
/// The same as far as the Π's text goes on with Πs, and where that is.
/// The type of a variable, a constant, a Kan operation, or an elimination of such; none of anything else, or in a trial that is cut short.
/// What is left of the function type `ty` after the kids of `v` from `from` up to `to`; or none.
fn along_text(m: &mut M, pi: T, v: T, mut from: usize, to: usize) -> (T, usize) {
fn anew(m: &mut M, g: &G, cx: T, v: T) -> T {
fn of_frame(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn along(m: &mut M, g: &G, cx: T, mut ty: T, v: T, mut from: usize, to: usize) -> T {
pub fn type_of(m: &mut M, g: &G, cx: T, v: T) -> T {
use crate::prelude::*;
use crate::{cof, data, globals, kan};
}
}
}
}
}
