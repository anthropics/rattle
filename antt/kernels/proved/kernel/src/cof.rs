// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cofibrations. A context `cx` is a value: a consistent conjunction of what is assumed.
//!
//! It is a HELD leaf, or `CAND [atoms, HELD]`, where `atoms` is TOP or `CAND [atoms, atom]`. An atom is a variable of 𝔽, or
//! `CEQ [x, r]`, which sends the class of the variable x to r.
use crate::prelude::*;
use store::{get, put};

/// Nothing is assumed.
pub fn outermost(m: &mut M) -> T {
    mk0(m, HELD, 0)
}

/// Every symbol is assumed, so that all seals are open.
pub fn unsealed(m: &mut M) -> T {
    mk0(m, HELD, 1)
}

#[inline(always)]
fn held(cx: T) -> T {
    if tag(cx) == CAND { kid(cx, 1) } else { cx }
}

/// The part of `cx` that can matter to values with these marks.
#[inline(always)]
pub fn narrow(cx: T, marks: u8) -> T {
    if advice::cof::has_atoms(marks) {
        cx
    } else {
        held(cx)
    }
}

/// 0, 1 or a variable of 𝕀.
#[inline(always)]
pub fn is_dim(r: T) -> bool {
    tag(r) == I0 || tag(r) == I1 || tag(r) == FVAR && tag(kid(r, 0)) == DIMT
}

/// The end or the variable that stands for the class of a dimension.
pub fn class_of(cx: T, mut r: T) -> T {
    assert!(is_dim(r));
    let mut rest = cx;
    while tag(rest) == CAND {
        let atom = kid(rest, 1);
        if tag(atom) == CEQ && same(kid(atom, 0), r) {
            r = kid(atom, 1);
            rest = cx;
        } else {
            rest = kid(rest, 0);
        }
    }
    r
}

/// Two dimensions are equal under `cx`.
#[inline(always)]
pub fn same_dim(cx: T, r: T, s: T) -> bool {
    same(class_of(cx, r), class_of(cx, s))
}

/// I0 or I1, if the dimension is that end under `cx`; else some other tag.
#[inline(always)]
pub fn end_of(cx: T, r: T) -> u8 {
    tag(class_of(cx, r))
}

fn is_assumed(mut cx: T, alpha: T) -> bool {
    while tag(cx) == CAND {
        if same(kid(cx, 1), alpha) {
            return true;
        }
        cx = kid(cx, 0);
    }
    false
}

/// Both sides of ∧ and ∨ are read, so that φ is known to be a cofibration.
fn truth(m: &mut M, cx: T, phi: T) -> bool {
    let phi = expose(m, phi);
    match tag(phi) {
        TOP => true,
        BOT => false,
        SYM => advice::cof::has(&mut m.adv, cx, aux(phi)),
        CEQ => same_dim(cx, kid(phi, 0), kid(phi, 1)),
        CAND => {
            let a = knot::holds(m, cx, kid(phi, 0));
            let b = knot::holds(m, cx, kid(phi, 1));
            a && b
        }
        COR => {
            let a = knot::holds(m, cx, kid(phi, 0));
            let b = knot::holds(m, cx, kid(phi, 1));
            a || b
        }
        FVAR => {
            want(tag(kid(phi, 0)) == COFT, EXPECTED_COFIBRATION);
            is_assumed(cx, phi)
        }
        _ => no!(EXPECTED_COFIBRATION),
    }
}

/// `cx` entails φ. What is no cofibration is refused.
pub fn holds(m: &mut M, cx: T, phi: T) -> bool {
    if advice::cof::is_small(&mut m.adv, cx, phi) {
        return truth(m, cx, phi);
    }
    let known = get(&m.memo, MEMO_HOLDS, cx, phi, none(), none());
    if !is_none(known) {
        return aux(known) == 1;
    }
    let it = truth(m, cx, phi);
    let answer = mk0(m, NAT, if it { 1 } else { 0 });
    put(&mut m.memo, MEMO_HOLDS, cx, phi, none(), none(), answer);
    it
}

fn with_atom(m: &mut M, cx: T, atom: T) -> T {
    let before = if tag(cx) == CAND {
        kid(cx, 0)
    } else {
        mk0(m, TOP, 0)
