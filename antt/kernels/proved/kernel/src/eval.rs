// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluation. In a trial that is cut short, any of these may stop early.
//!
//! The machine is a text in an environment, or a value, at a stack of arguments (the first on top). If it is `eager` it goes to the
//! head form; else it unfolds no definition, hypothesis or Kan operation. A `true` beside a result says that it is at its end.
use crate::advice::eval as how;
use crate::iota::*;
use crate::prelude::*;
use crate::{code, cof, cube, globals, kan, native};
use store::{cell, set_cell};

// Cells.

#[inline(always)]
fn cell_kind(eager: bool) -> u8 {
    if eager { MEMO_WHNF } else { MEMO_OPEN }
}

/// What the value is known to come to, or none.
#[inline(always)]
fn at_hand(m: &M, cx: T, eager: bool, v: T) -> T {
    if how::inert(v) {
        v
    } else {
        cell(&m.memo, cell_kind(eager), cof::narrow(cx, marks(v)), v)
    }
}

#[inline(always)]
fn normal(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> T {
    let r = at_hand(m, cx, eager, v);
    if is_none(r) {
        knot::eval_force(m, g, cof::narrow(cx, marks(v)), eager, v)
    } else {
        r
    }
}

/// As far as it goes with no definition, hypothesis or Kan operation unfolded.
#[inline(always)]
pub fn opened(m: &mut M, g: &G, cx: T, v: T) -> T {
    normal(m, g, cx, false, v)
}

/// The head form.
#[inline(always)]
pub fn whnf(m: &mut M, g: &G, cx: T, v: T) -> T {
    normal(m, g, cx, true, v)
}

/// The head form if it has been computed, else none.
#[inline(always)]
pub fn known(m: &M, cx: T, v: T) -> T {
    at_hand(m, cx, true, v)
}

fn hand_out(m: &mut M, cx: T, eager: bool, waiting: &Vec<T>, r: T) {
    let mut k = 0;
    while k < waiting.len() {
        set_cell(&mut m.memo, cell_kind(eager), cx, waiting[k], r);
        k += 1;
    }
}

/// The value is at its end.
#[inline(always)]
fn rests(m: &mut M, cx: T, eager: bool, v: T) {
    if !how::inert(v) && !advice::cut(&m.adv) {
        set_cell(
            &mut m.memo,
            cell_kind(eager),
            cof::narrow(cx, marks(v)),
            v,
            v,
        );
    }
}

#[inline(always)]
fn chase(m: &mut M, g: &G, cx: T, eager: bool, waiting: &mut Vec<T>, mut v: T) -> T {
    loop {
        if advice::tick(&mut m.adv, 1) {
            return v;
        }
        waiting.push(v);
        let (r, end) = reduce(m, g, cx, eager, v);
        if end {
            rests(m, cx, eager, r);
            return r;
        }
        let known = at_hand(m, cx, eager, r);
        if !is_none(known) {
            return known;
        }
        if !same(cof::narrow(cx, marks(r)), cx) {
            return normal(m, g, cx, eager, r);
        }
        v = r;
    }
}

/// Goes on to the end, and gives that to all that was passed on the way.
pub fn force(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> T {
    let mut waiting = buffer(m);
    let r = chase(m, g, cx, eager, &mut waiting, v);
    if !advice::cut(&m.adv) {
        hand_out(m, cx, eager, &waiting, r);
    }
    release(m, waiting);
    r
}

// Texts.

/// An application of a variable or a constant, for which no node is made.
#[inline(always)]
fn directly(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    let mut s = buffer(m);
    push_arguments(m, g, cx, eager, e, t, &mut s);
    let f = stop(m, g, cx, eager, e, kid(t, 0));
    let r = apply(m, g, cx, eager, false, f, &mut s).0;
    release(m, s);
    r
}

/// What a text comes to.
pub fn head(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    let v = if tag(t) == PROJ {
        stop(m, g, cx, eager, e, t)
    } else if how::is_operation(&m.adv, eager, t) {
        operation(m, g, cx, true, e, t)
    } else if tag(t) == APP && how::is_direct(&m.adv, eager, t) {
        directly(m, g, cx, eager, e, t)
    } else {
        later(m, e, t)
    };
    normal(m, g, cx, eager, v)
}

#[inline(always)]
fn principal(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    if tag(t) == BVAR {
        normal(m, g, cx, eager, lookup(e, aux(t) as usize))
    } else {
        knot::eval_head(m, g, cx, eager, e, t)
    }
}

#[inline(always)]
fn argument(m: &mut M, g: &G, cx: T, eager: bool, strict: bool, e: &Env, t: T) -> T {
    if strict {
        principal(m, g, cx, eager, e, t)
    } else if how::is_operation(&m.adv, eager, t) && !advice::put_off(t) {
        knot::eval_operation(m, g, cx, false, e, t)
    } else {
        later(m, e, t)
    }
}

/// The head form if it has been computed, else the value.
#[inline(always)]
fn so_far(m: &M, cx: T, v: T) -> T {
    let r = known(m, cx, v);
    if is_none(r) { v } else { r }
}

/// An operation at two texts: its answer if that is cheap. `strict`: they are forced from the left, as long as they are numerals.
pub fn operation(m: &mut M, g: &G, cx: T, strict: bool, e: &Env, t: T) -> T {
    let c = kid(t, 0);
    assert!(tag(t) == APP && len(t) == 3 && closed(c) && !has_params(c));
    let x = argument(m, g, cx, true, strict, e, kid(t, 1));
    let y = argument(m, g, cx, true, how::goes_on(strict, x), e, kid(t, 2));
    let (a, b) = (so_far(m, cx, x), so_far(m, cx, y));
    let r = native::at_sight(m, g, c, a, b);
    if !is_none(r) {
        return r;
    }
    let f = later(m, e, c);
    mk3(m, APP, 0, f, x, y)
}

#[inline(always)]
fn push_arguments(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T, s: &mut Vec<T>) {
    let first = how::needed_first(&m.adv, g, cx, eager, e, t);
    let mut i = len(t);
    while i > 1 {
        i -= 1;
        s.push(argument(m, g, cx, eager, i == first, e, kid(t, i)));
    }
}

/// Takes the scrutinee of the cases `t` to its end, in its place. The answer is the constructor that it is, or none.
#[inline(always)]
fn scrutinize(m: &mut M, g: &G, cx: T, eager: bool, t: T, s: &mut Vec<T>) -> T {
    let n = indices(g, t);
    if n >= s.len() {
        return none();
    }
    let at = s.len() - 1 - n;
    let on = normal(m, g, cx, eager, s[at]);
    replace(s, at, on);
    if tag(on) == CON {
        on
    } else if native::is_literal(on) {
        native::peel(m, g, on)
    } else {
        none()
    }
}

/// The value of a text at which the machine stops.
#[inline(always)]
fn stop(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    if tag(t) == PROJ {
        let r = principal(m, g, cx, eager, e, kid(t, 0));
        project(m, r, aux(t)).0
    } else if how::layered(t) {
        layer(m, e, t)
    } else {
        later(m, e, t)
    }
}

/// Runs a text until its head is a value.
fn run(m: &mut M, g: &G, cx: T, eager: bool, e: &mut Env, mut t: T, s: &mut Vec<T>) -> T {
    loop {
        let k = tag(t);
        if k == APP {
            if how::is_operation(&m.adv, eager, t) {
                return operation(m, g, cx, true, e, t);
            }
            push_arguments(m, g, cx, eager, e, t, s);
            t = kid(t, 0);
        } else if (k == LAM || k == LAMP) && s.len() > 0 {
            bind(e, pop(s));
            t = kid(t, (k - LAM) as usize);
        } else if k == CASES {
            let con = scrutinize(m, g, cx, eager, t, s);
            if is_none(con) {
                return later(m, e, t);
            }
            t = iota(m, g, e, t, none(), con, s);
        } else if k == LET {
            let x = if mask(kid(t, 2)) & 1 == 0 {
                none()
            } else {
                later(m, e, kid(t, 1))
            };
            bind(e, x);
            t = kid(t, 2);
        } else if k == THE {
            t = kid(t, 1);
        } else {
            return stop(m, g, cx, eager, e, t);
        }
    }
}

/// The same of a value's own text.
#[inline(always)]
fn run_value(m: &mut M, g: &G, cx: T, eager: bool, f: T, s: &mut Vec<T>) -> T {
    let next = code::by_code(m, g, cx, eager, f, s);
    if !is_none(next) {
        return next;
    }
    let mut e = enter(m, f);
    let r = run(m, g, cx, eager, &mut e, text(f), s);
    leave(m, e);
    r
}

// A value at arguments. Each rule gives the next head, or none if the head is stuck.

#[inline(always)]
fn went(v: T) -> T {
    assert!(!is_none(v));
    v
}

/// The eliminator at a formal composite or coercion, or at a path constructor.
fn higher(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
    let n = indices(g, text(f)) + 1;
    if n > s.len() || !how::is_higher(s[s.len() - n]) {
        return none();
    }
    let cases = expose(m, f);
    assert!(tag(cases) == CASES && len(cases) > 0);
    let mut kids = buffer(m);
    push_kids(&mut kids, cases, 0, len(cases));
    push_top(&mut kids, s, n);
    let whole = finish(m, APP, 0, kids);
    let r = kan::eliminate(m, g, cx, whole);
    if !is_none(r) {
        s.truncate(s.len() - n);
    }
    r
}

/// `fire`: also in a hypothesis, and at what is no point.
#[inline(always)]
fn cases(m: &mut M, g: &G, cx: T, eager: bool, fire: bool, f: T, s: &mut Vec<T>) -> T {
    let con = scrutinize(m, g, cx, eager, text(f), s);
    if is_none(con) {
        return higher(m, g, cx, f, s);
    }
    if !fire && how::recurs(g, text(f), con) {
        return none();
    }
    let next = code::by_code(m, g, cx, eager, f, s);
    if !is_none(next) {
        return next;
    }
    let mut e = enter(m, f);
    let t = iota(m, g, &mut e, text(f), f, con, s);
    let r = run(m, g, cx, eager, &mut e, t, s);
    leave(m, e);
    went(r)
}

fn body(m: &mut M, g: &G, cx: T, c: T) -> T {
    let t = globals::body_text(m, g, cx, c);
    if is_none(t) {
        t
    } else {
        at_levels(m, kid(c, 0), t)
    }
}

/// An operation's answer, or else a definition's body.
fn unfold(m: &mut M, g: &G, cx: T, c: T, s: &mut Vec<T>) -> T {
    let n = native::arity(g, c);
    if n > s.len() {
        return none();
    }
    if n > 0 {
        let call = spine(m, APP, c, s, n);
        let r = native::operate(m, g, cx, call);
        if !is_none(r) {
            s.truncate(s.len() - n);
            return r;
        }
