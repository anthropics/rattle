





















                of_both(m, cx, kid(phi, 0), kid(phi, 1))
                of_both(m, cx, kid(phi, 1), kid(phi, 0))
            a && b
            a || b
            if advice::cof::right_first(phi) {
            is_assumed(cx, phi)
            let a = knot::holds(m, cx, kid(phi, 0));
            let a = knot::holds(m, cx, kid(phi, 0));
            let b = knot::holds(m, cx, kid(phi, 1));
            let b = knot::holds(m, cx, kid(phi, 1));
            let inner = with_atom(m, cx, phi);
            mk1(m, LIST, 0, inner)
            out.push(kid(more, k));
            r = kid(atom, 1);
            rest = cx;
            rest = kid(rest, 0);
            return false;
            return true;
            want(tag(kid(phi, 0)) == COFT, EXPECTED_COFIBRATION);
            }
            } else {
        (r, s)
        (s, r)
        _ => no!(EXPECTED_COFIBRATION),
        _ => {
        add_new(m, &mut out, more);
        BOT => false,
        BOT => mk0(m, LIST, 0),
        CAND => {
        CAND => {
        CEQ => equate(m, cx, kid(phi, 0), kid(phi, 1)),
        CEQ => same_dim(cx, kid(phi, 0), kid(phi, 1)),
        COR => of_either(m, cx, kid(phi, 0), kid(phi, 1)),
        COR => {
        cx
        cx = kid(cx, 0);
        FVAR => {
        held(cx)
        if !holds(m, kid(all, k), psi) {
        if at >= out.len() || !same(out[at], kid(more, k)) {
        if same(kid(cx, 1), alpha) {
        if tag(atom) == CEQ && same(kid(atom, 0), r) {
        k += 1;
        k += 1;
        k += 1;
        kid(cx, 0)
        let at = advice::cof::place(&mut m.adv, out, before, kid(more, k));
        let atom = kid(rest, 1);
        let inner = with_symbols(m, cx, set);
        let more = knot::clauses(m, kid(first, k), psi);
        mk0(m, TOP, 0)
        mk2(m, CAND, 0, kid(cx, 0), set)
        return aux(known) == 1;
        return known;
        return mk0(m, LIST, 0);
        return mk1(m, LIST, 0, cx);
        return mk1(m, LIST, 0, cx);
        return mk1(m, LIST, 0, inner);
        return truth(m, cx, phi);
        set
        SYM => advice::cof::has(&mut m.adv, cx, aux(phi)),
        TOP => true,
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
    add_new(m, &mut out, first);
    add_new(m, &mut out, second);
    all
    assert!(is_dim(r));
    false
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    if !is_none(known) {
    if !is_none(known) {
    if advice::cof::has_atoms(marks) {
    if advice::cof::is_small(&mut m.adv, cx, phi) {
    if holds(m, cx, phi) {
    if same(r, s) {
    if set != 0 {
    if tag(cx) == CAND {
    if tag(cx) == CAND { kid(cx, 1) } else { cx }
    if tag(from) == I1 && tag(to) == I0 {
    it
    let (from, to) = if advice::cof::is_later(r, s) {
    let all = clauses(m, cx, phi);
    let all = split(m, cx, phi);
    let answer = mk0(m, NAT, if it { 1 } else { 0 });
    let atom = mk2(m, CEQ, 0, from, to);
    let atoms = mk2(m, CAND, 0, before, atom);
    let before = if tag(cx) == CAND {
    let before = out.len();
    let first = knot::clauses(m, cx, phi);
    let first = knot::clauses(m, cx, phi);
    let inner = with_atom(m, cx, atom);
    let it = truth(m, cx, phi);
    let known = get(&m.memo, MEMO_CLAUSES, cx, phi, none(), none());
    let known = get(&m.memo, MEMO_HOLDS, cx, phi, none(), none());
    let mut k = 0;
    let mut k = 0;
    let mut k = 0;
    let mut out = buffer(m);
    let mut out = buffer(m);
    let mut rest = cx;
    let phi = expose(m, phi);
    let phi = expose(m, phi);
    let r = class_of(cx, r);
    let s = class_of(cx, s);
    let second = knot::clauses(m, cx, psi);
    let set = advice::cof::assume(&mut m.adv, cx, phi);
    let set = mk0(m, HELD, set);
    match tag(phi) {
    match tag(phi) {
    mk0(m, HELD, 0)
    mk0(m, HELD, 1)
    mk1(m, LIST, 0, inner)
    mk2(m, CAND, 0, atoms, held(cx))
    put(&mut m.memo, MEMO_CLAUSES, cx, phi, none(), none(), all);
    put(&mut m.memo, MEMO_HOLDS, cx, phi, none(), none(), answer);
    r
    same(class_of(cx, r), class_of(cx, s))
    same(phi, psi) || entails(m, cx, phi, psi) && entails(m, cx, psi, phi)
    tag(class_of(cx, r))
    tag(r) == I0 || tag(r) == I1 || tag(r) == FVAR && tag(kid(r, 0)) == DIMT
    true
    while k < len(all) {
    while k < len(first) {
    while k < len(more) {
    while tag(cx) == CAND {
    while tag(rest) == CAND {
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
    } else {
    } else {
    } else {
    } else {
    };
    };
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `CEQ [x, r]`, which sends the class of the variable x to r.
//! Cofibrations. A context `cx` is a value: a consistent conjunction of what is assumed.
//! It is a HELD leaf, or `CAND [atoms, HELD]`, where `atoms` is TOP or `CAND [atoms, atom]`. An atom is a variable of 𝔽, or
/// 0, 1 or a variable of 𝕀.
/// `cx` entails φ. What is no cofibration is refused.
/// A LIST of consistent contexts that each entail `cx` and φ, and that together cover them.
/// Appends the clauses of a LIST that are not there yet.
/// Both sides of ∧ and ∨ are read, so that φ is known to be a cofibration.
/// Each entails the other under `cx`.
/// Every symbol is assumed, so that all seals are open.
/// I0 or I1, if the dimension is that end under `cx`; else some other tag.
/// Nothing is assumed.
/// The clauses of `r = s`: one or none.
/// The end or the variable that stands for the class of a dimension.
/// The part of `cx` that can matter to values with these marks.
/// Two dimensions are equal under `cx`.
/// ψ holds wherever `cx` and φ do.
fn add_new(m: &mut M, out: &mut Vec<T>, more: T) {
fn held(cx: T) -> T {
fn is_assumed(mut cx: T, alpha: T) -> bool {
fn of_both(m: &mut M, cx: T, phi: T, psi: T) -> T {
fn of_either(m: &mut M, cx: T, phi: T, psi: T) -> T {
fn split(m: &mut M, cx: T, phi: T) -> T {
fn truth(m: &mut M, cx: T, phi: T) -> bool {
fn with_atom(m: &mut M, cx: T, atom: T) -> T {
fn with_symbols(m: &mut M, cx: T, set: u64) -> T {
pub fn class_of(cx: T, mut r: T) -> T {
pub fn clauses(m: &mut M, cx: T, phi: T) -> T {
pub fn end_of(cx: T, r: T) -> u8 {
pub fn entails(m: &mut M, cx: T, phi: T, psi: T) -> bool {
pub fn equate(m: &mut M, cx: T, r: T, s: T) -> T {
pub fn equivalent(m: &mut M, cx: T, phi: T, psi: T) -> bool {
pub fn holds(m: &mut M, cx: T, phi: T) -> bool {
pub fn is_dim(r: T) -> bool {
pub fn narrow(cx: T, marks: u8) -> T {
pub fn outermost(m: &mut M) -> T {
pub fn same_dim(cx: T, r: T, s: T) -> bool {
pub fn unsealed(m: &mut M) -> T {
use crate::prelude::*;
use store::{get, put};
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
