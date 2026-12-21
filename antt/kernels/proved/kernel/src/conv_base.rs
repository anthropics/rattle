





            return false;
        if !knot::eq(m, g, kid(all, k), ty, a, b) {
        k += 1;
        return true;
        }
    assert!(tag(ty) != HOW);
    fresh(m, cx, dom, ty, a, b)
    fvar(m, above(above(above(above(top(cx), dom), ty), a), b), dom)
    if same(a, b) {
    let all = cof::clauses(m, cx, phi);
    let dom = mk0(m, DIMT, 0);
    let dom = mk0(m, DIMT, 0);
    let mut k = 0;
    let x = app(m, a, z);
    let y = app(m, b, z);
    let z = fvar(m, above(above(above(above(top(cx), phi), ty), a), b), dom);
    true
    ty
    under(m, g, cx, phi, ty, x, y)
    while k < len(all) {
    }
    }
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Conversion under a binder or a hypothesis. `knot::eq` is told the type of its sides by a value; or by HOW [a neutral of that
//! type]; or not at all, by none.
/// A type that is given, and is no HOW.
/// A variable of the type `dom` that is fresh for all these.
/// Equal where φ holds. `ty` is a value or none.
/// Two lines in `ty`, or with none of types, are equal where φ holds.
pub fn fresh(m: &mut M, cx: T, dom: T, ty: T, a: T, b: T) -> T {
pub fn fresh_dim(m: &mut M, cx: T, ty: T, a: T, b: T) -> T {
pub fn given(ty: T) -> T {
pub fn lines(m: &mut M, g: &G, cx: T, phi: T, ty: T, a: T, b: T) -> bool {
pub fn under(m: &mut M, g: &G, cx: T, phi: T, ty: T, a: T, b: T) -> bool {
use crate::cof;
use crate::prelude::*;
}
}
}
}
}
