






















































                later(m, e, kid(t, 1))
                none()
                return later(m, e, t);
                return operation(m, g, cx, true, e, t);
            &mut m.memo,
            (v, true)
            advance(m, g, cx, eager, fresh, f, s)
            bind(e, pop(s));
            bind(e, x);
            call(m, g, cx, fresh, f, s)
            cases(m, g, cx, eager, eager, f, s)
            cell_kind(eager),
            cof::narrow(cx, marks(v)),
            if how::is_operation(&m.adv, eager, t) {
            if is_none(con) {
            let con = scrutinize(m, g, cx, eager, t, s);
            let v = whnf(m, g, cx, s[at]);
            let x = if mask(kid(t, 2)) & 1 == 0 {
            none()
            none()
            object(m, f, s)
            or_rest(body(m, g, cx, v), v)
            push_arguments(m, g, cx, eager, e, t, s);
            replace(s, at, v);
            rests(m, cx, eager, r);
            return !same(r, v);
            return (spine(m, APP, f, s, s.len()), true);
            return how::head_waits(&mut m.adv, g, cx, v);
            return known;
            return none();
            return normal(m, g, cx, eager, r);
            return r;
            return r;
            return r;
            return stop(m, g, cx, eager, e, t);
            return true;
            return v;
            s.truncate(s.len() - n);
            t = iota(m, g, e, t, none(), con, s);
            t = kid(t, (k - LAM) as usize);
            t = kid(t, 0);
            t = kid(t, 1);
            t = kid(t, 2);
            v,
            v,
            }
            }
            } else {
            };
        (r, false)
        (v, true)
        (w, end)
        );
        _ => len(v),
        accumulate(m, g, cx, eager, fresh, f, s);
        APP => how::principal_of_application(g, v),
        apply(m, g, cx, false, false, f, &mut s).0
        at += 1;
        at_levels(m, kid(c, 0), t)
        CAP => 5,
        cases(m, g, cx, false, true, h, &mut s)
        cell(&m.memo, cell_kind(eager), cof::narrow(cx, marks(v)), v)
        directly(m, g, cx, eager, e, t)
        f
        f = next;
        fire(m, g, cx, v)
        fire(m, g, cx, w)
        frame(m, g, cx, eager, v)
        frame(m, g, cx, eager, v)
        frame_on(m, g, cx, true, w)
        fresh = false;
        function(m, g, cx, eager, f, s)
        h
        hand_out(m, cx, eager, &waiting, r);
        i -= 1;
        if !is_none(known) {
        if !is_none(r) {
        if !is_none(r) {
        if !is_none(r) {
        if !same(cof::narrow(cx, marks(r)), cx) {
        if advice::cut(&m.adv) {
        if advice::tick(&mut m.adv, 1) {
        if at >= len(v) || tag(kid(v, at)) == DEF && tag(v) == APP && at == 0 {
        if eager && native::arity(g, v) == 0 {
        if eager {
        if end {
        if how::is_data(v) {
        if how::is_due(g, at == needed, s[at]) {
        if how::shared_cases(&mut m.adv, eager, fresh, f, s) {
        if is_none(next) {
        if k == APP {
        k += 1;
        kid(v, 0)
        knot::eval_force(m, g, cof::narrow(cx, marks(v)), eager, v)
        knot::eval_head(m, g, cx, eager, e, t)
        knot::eval_operation(m, g, cx, false, e, t)
        later(m, e, t)
        later(m, e, t)
        later(m, e, t)
        layer(m, e, t)
        let (r, end) = reduce(m, g, cx, eager, v);
        let at = principal_at(g, v);
        let call = spine(m, APP, c, s, n);
        let k = tag(t);
        let known = at_hand(m, cx, eager, r);
        let next = if advice::tick(&mut m.adv, 1) {
        let p = knot::eval_step(m, g, cx, kid(v, at));
        let r = known(m, cx, v);
        let r = native::operate(m, g, cx, call);
        let r = normal(m, g, cx, eager, kid(v, 0));
        let r = principal(m, g, cx, eager, e, kid(t, 0));
        let r = short_answer(m, g, cx, c, s);
        native::peel(m, g, on)
        none()
        none()
        none()
        normal(m, g, cx, eager, f)
        normal(m, g, cx, eager, lookup(e, aux(t) as usize))
        object(m, c, s)
        on
        operation(m, g, cx, true, e, t)
        or_rest(kan::compute(m, g, cx, v), v)
        or_rest(kan::named(m, g, cx, v), v)
        part
        path_constructor(m, g, cx, f, s)
        principal(m, g, cx, eager, e, t)
        PROJ | EAPP | OUTS => 0,
        project(m, r, aux(t)).0
        project(m, r, aux(v))
        push_back(&mut s, v, 1);
        push_back(s, h, 1);
        r
        reduce_cube(m, g, cx, eager, v)
        reduce_other(m, g, cx, true, v).0
        replay(m, g, cx, v, p)
        return f;
        return higher(m, g, cx, f, s);
        return known;
        return next;
        return next;
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return r;
        return reduce_other(m, g, cx, eager, v);
        return rigid(m, g, cx, fresh, c, s);
        return v;
        return whnf(m, g, cx, v);
        run_value(m, g, cx, eager, v, &mut s)
        s.push(argument(m, g, cx, eager, i == first, e, kid(t, i)));
        s.truncate(0);
        s.truncate(n);
        s.truncate(s.len() - n);
        saturate(m, g, f, s)
        set_cell(
        set_cell(&mut m.memo, cell_kind(eager), cx, waiting[k], r);
        stop(m, g, cx, eager, e, t)
        store::put(&mut m.memo, MEMO_STEP, cx, v, none(), none(), r);
        t
        unfold(m, g, cx, c, s)
        unfold(m, g, cx, h, &mut s)
        v
        v
        v = kid(v, at);
        v = r;
        VPROJ => 4,
        w
        waiting.push(v);
        went(kid(h, 0))
        went(run_value(m, g, cx, eager, f, s))
        went(whnf(m, g, cx, part))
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
        } else if (k == LAM || k == LAMP) && s.len() > 0 {
        } else if k == CASES {
        } else if k == LET {
        } else if k == THE {
        } else {
        } else {
        } else {
        } else {
        } else {
        };
    (f, false)
    apply(m, g, cx, true, false, f, s).0
    assert!(!is_none(v));
    assert!(tag(cases) == CASES && len(cases) > 0);
    assert!(tag(t) == APP && len(t) == 3 && closed(c) && !has_params(c));
    at_hand(m, cx, true, v)
    body(m, g, cx, c)
    cx: T,
    eager: bool,
    f
    g: &G,
    if !advice::cut(&m.adv) {
    if !advice::cut(&m.adv) {
    if !fire && how::recurs(g, text(f), con) {
    if !how::inert(v) && !advice::cut(&m.adv) {
    if !is_none(known) {
    if !is_none(next) {
    if !is_none(next) {
    if !is_none(r) {
    if !is_none(r) {
    if !is_none(r) {
    if !is_none(r) {
    if !is_none(r) {
    if eager && end {
    if eager { MEMO_WHNF } else { MEMO_OPEN }
    if fresh {
    if how::inert(v) {
    if how::inert(v) || advice::tick(&mut m.adv, 1) {
    if how::on_numerals(&mut m.adv, g, c, s.len()) {
    if is_none(con) {
    if is_none(r) {
    if is_none(r) { (v, true) } else { (r, false) }
    if is_none(r) { v } else { r }
    if is_none(t) {
    if k == LAM || k == LAMP {
    if k == PROJ {
    if n == 0 {
    if n > 0 {
    if n > s.len() {
    if n > s.len() {
    if n > s.len() || !how::is_higher(s[s.len() - n]) {
    if n >= s.len() {
    if s.len() == 0 {
    if same(f, c) {
    if same(r, v) {
    if strict {
    if tag(h) == APP {
    if tag(on) == CON {
    if tag(t) == BVAR {
    if tag(t) == PROJ {
    if tag(v) != APP && !how::is_text(v) {
    if tag(x) != NAT {
    leave(m, e);
    leave(m, e);
    let (a, b) = (so_far(m, cx, x), so_far(m, cx, y));
    let (w, end) = frame_on(m, g, cx, false, v);
    let at = principal_at(g, v);
    let at = principal_at(g, v);
    let at = principal_at(g, v);
    let at = s.len() - 1 - n;
    let c = kid(t, 0);
    let cases = expose(m, f);
    let con = scrutinize(m, g, cx, eager, text(f), s);
    let cx = cof::narrow(cx, marks(v));
    let f = if former(h) == CASES {
    let f = if tag(v) == APP {
    let f = later(m, e, c);
    let f = spine(m, CASES, c, s, n);
    let f = stop(m, g, cx, eager, e, kid(t, 0));
    let f = went(whnf(m, g, cx, c));
    let first = how::needed_first(&m.adv, g, cx, eager, e, t);
    let h = if how::flattened(f) {
    let h = kid(v, 0);
    let k = former(f);
    let k = tag(v);
    let known = store::get(&m.memo, MEMO_STEP, cx, v, none(), none());
    let mut at = how::first_looked_at(eager, fresh, s.len());
    let mut e = enter(m, f);
    let mut e = enter(m, f);
    let mut i = len(t);
    let mut k = 0;
    let mut kids = buffer(m);
    let mut s = buffer(m);
    let mut s = buffer(m);
    let mut s = buffer(m);
    let mut waiting = buffer(m);
    let n = how::shared(g, c);
    let n = how::shared_call(&mut m.adv, g, cx, fresh, c, f, s.len());
    let n = indices(g, t);
    let n = indices(g, text(f)) + 1;
    let n = native::arity(g, c);
    let n = s.len() - 2;
    let needed = how::accumulator(&mut m.adv, g, eager, fresh, f, s);
    let next = code::by_code(m, g, cx, eager, f, s);
    let next = code::by_code(m, g, cx, eager, f, s);
    let on = normal(m, g, cx, eager, s[at]);
    let p = normal(m, g, cx, eager, kid(v, at));
    let part = spine(m, APP, c, s, n);
    let r = apply(m, g, cx, eager, false, f, &mut s).0;
    let r = apply(m, g, cx, eager, tag(v) == APP, f, &mut s);
    let r = at_hand(m, cx, eager, v);
    let r = chase(m, g, cx, eager, &mut waiting, v);
    let r = cube::on_face(m, g, cx, v);
    let r = cube::on_face(m, g, cx, v);
    let r = if at > 0 && tag(w) == APP {
    let r = if at >= len(v) {
    let r = if is_none(f) {
    let r = kan::eliminate(m, g, cx, whole);
    let r = known(m, cx, v);
    let r = native::at_sight(m, g, c, a, b);
    let r = native::at_sight(m, g, c, x, y);
    let r = run(m, g, cx, eager, &mut e, t, s);
    let r = run(m, g, cx, eager, &mut e, text(f), s);
    let r = spine(m, APP, f, s, s.len());
    let r = step_anew(m, g, cx, v);
    let t = globals::body_text(m, g, cx, c);
    let t = iota(m, g, &mut e, text(f), f, con, s);
    let v = if tag(t) == PROJ {
    let v = spine(m, APP, c, s, s.len());
    let w = with_kid(m, v, at, p);
    let w = with_kid(m, v, at, p);
    let whole = finish(m, APP, 0, kids);
    let x = argument(m, g, cx, true, strict, e, kid(t, 1));
    let x = whnf(m, g, cx, s[n + 1]);
    let y = argument(m, g, cx, true, how::goes_on(strict, x), e, kid(t, 2));
    let y = whnf(m, g, cx, s[n]);
    loop {
    loop {
    loop {
    m: &mut M,
    match tag(v) {
    mk3(m, APP, 0, f, x, y)
    mut f: T,
    mut fresh: bool,
    normal(m, g, cx, eager, v)
    normal(m, g, cx, false, v)
    normal(m, g, cx, true, v)
    opened(m, g, cx, r)
    opened(m, g, cx, r)
    or_rest(cube::eliminate(m, g, cx, w), w)
    push_arguments(m, g, cx, eager, e, t, &mut s);
    push_back(&mut s, v, 1);
    push_kids(&mut kids, cases, 0, len(cases));
    push_top(&mut kids, s, n);
    r
    r
    r
    r
    r
    r
    r
    r
    r
    r
    release(m, s);
    release(m, s);
    release(m, s);
    release(m, waiting);
    replace(s, at, on);
    s.truncate(0);
    s.truncate(s.len() - n);
    s.truncate(s.len() - n);
    s: &mut Vec<T>,
    v
    went(r)
    while at < s.len() {
    while i > 1 {
    while k < waiting.len() {
    while s.len() > 0 {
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
    } else if how::computes(eager, v) {
    } else if how::is_internal(v) {
    } else if how::is_operation(&m.adv, eager, t) && !advice::put_off(t) {
    } else if how::is_operation(&m.adv, eager, t) {
    } else if how::layered(t) {
    } else if k == CASES {
    } else if k == DEF {
    } else if k == EAPP || k == OUTS {
    } else if native::is_literal(on) {
    } else if same(h, f) {
    } else if tag(f) == DEF {
    } else if tag(f) == ELIM {
    } else if tag(f) == PATHCON {
    } else if tag(h) == DEF {
    } else if tag(t) == APP && how::is_direct(&m.adv, eager, t) {
    } else if tag(v) == APP && how::fires(v, at) {
    } else if tag(v) == VPROJ || tag(v) == CAP {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    };
    };
    };
    };
    };
    };
    };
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
) -> (T, bool) {
// A value alone.
// A value at arguments. Each rule gives the next head, or none if the head is stuck.
// Cells.
// Copyright 2026 Anthropic PBC
// For conversion.
// SPDX-License-Identifier: Apache-2.0
// Texts.
//!
//! Evaluation. In a trial that is cut short, any of these may stop early.
//! head form; else it unfolds no definition, hypothesis or Kan operation. A `true` beside a result says that it is at its end.
//! The machine is a text in an environment, or a value, at a stack of arguments (the first on top). If it is `eager` it goes to the
/// `fire`: also in a hypothesis, and at what is no point.
/// A call is made as a node of the arguments that the body binds; `fresh`: it is that node.
/// A constant that is its own head form.
/// An application of a variable or a constant, for which no node is made.
/// An EAPP, OUTS, VPROJ or CAP. Its boundary is looked at before its principal is unfolded.
/// An operation at two texts: its answer if that is cheap. `strict`: they are forced from the left, as long as they are numerals.
/// An operation's answer, or else a definition's body.
/// Any other head is taken to its end first.
/// As far as it goes with no definition, hypothesis or Kan operation unfolded.
/// Forces an argument that every case of a recursion needs, so that no chain of thunks grows in it, and those that are short sums,
/// Goes on to the end, and gives that to all that was passed on the way.
/// One step of an application, in which the principal has taken its own.
/// One step of what waits, opened.
/// Runs a text until its head is a value.
/// so that equal calls are one node.
/// Takes the scrutinee of the cases `t` to its end, in its place. The answer is the constructor that it is, or none.
/// The answer of an operation at the first two arguments, if they are short numerals.
/// The elimination `v` on `p` in place of its principal, opened.
/// The eliminator at a formal composite or coercion, or at a path constructor.
/// The head form if it has been computed, else none.
/// The head form if it has been computed, else the value.
/// The head form.
/// The place of what a value eliminates; its length if it is no elimination.
/// The same of a value's own text.
/// The value is at its end.
/// The value of a text at which the machine stops.
/// The whole application as a node, whose cell shares it.
/// Until the arguments are used up, or the head is stuck.
/// What a text comes to.
/// What the value is known to come to, or none.
/// Whether `whnf` may change a value that `opened` gave.
fn accumulate(m: &mut M, g: &G, cx: T, eager: bool, fresh: bool, f: T, s: &mut Vec<T>) {
fn advance(m: &mut M, g: &G, cx: T, eager: bool, fresh: bool, f: T, s: &mut Vec<T>) -> T {
fn apply(
fn argument(m: &mut M, g: &G, cx: T, eager: bool, strict: bool, e: &Env, t: T) -> T {
fn at_hand(m: &M, cx: T, eager: bool, v: T) -> T {
fn body(m: &mut M, g: &G, cx: T, c: T) -> T {
fn call(m: &mut M, g: &G, cx: T, fresh: bool, c: T, s: &mut Vec<T>) -> T {
fn cases(m: &mut M, g: &G, cx: T, eager: bool, fire: bool, f: T, s: &mut Vec<T>) -> T {
fn cell_kind(eager: bool) -> u8 {
fn chase(m: &mut M, g: &G, cx: T, eager: bool, waiting: &mut Vec<T>, mut v: T) -> T {
fn directly(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
fn fire(m: &mut M, g: &G, cx: T, v: T) -> T {
fn frame(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
fn frame_on(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
fn function(m: &mut M, g: &G, cx: T, eager: bool, f: T, s: &mut Vec<T>) -> T {
fn hand_out(m: &mut M, cx: T, eager: bool, waiting: &Vec<T>, r: T) {
fn higher(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
fn normal(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> T {
fn object(m: &mut M, f: T, s: &mut Vec<T>) -> T {
fn or_rest(r: T, v: T) -> (T, bool) {
fn path_constructor(m: &mut M, g: &G, cx: T, c: T, s: &mut Vec<T>) -> T {
fn principal(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
fn push_arguments(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T, s: &mut Vec<T>) {
fn reduce(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
fn reduce_cube(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
fn reduce_other(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
fn rests(m: &mut M, cx: T, eager: bool, v: T) {
fn rigid(m: &mut M, g: &G, cx: T, fresh: bool, c: T, s: &mut Vec<T>) -> T {
fn run(m: &mut M, g: &G, cx: T, eager: bool, e: &mut Env, mut t: T, s: &mut Vec<T>) -> T {
fn run_value(m: &mut M, g: &G, cx: T, eager: bool, f: T, s: &mut Vec<T>) -> T {
fn saturate(m: &mut M, g: &G, c: T, s: &mut Vec<T>) -> T {
fn scrutinize(m: &mut M, g: &G, cx: T, eager: bool, t: T, s: &mut Vec<T>) -> T {
fn short_answer(m: &mut M, g: &G, cx: T, c: T, s: &mut Vec<T>) -> T {
fn so_far(m: &M, cx: T, v: T) -> T {
fn step_anew(m: &mut M, g: &G, cx: T, v: T) -> T {
fn stop(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
fn unfold(m: &mut M, g: &G, cx: T, c: T, s: &mut Vec<T>) -> T {
fn went(v: T) -> T {
pub fn applied(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
pub fn force(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> T {
pub fn head(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
pub fn known(m: &M, cx: T, v: T) -> T {
pub fn opened(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn operation(m: &mut M, g: &G, cx: T, strict: bool, e: &Env, t: T) -> T {
pub fn principal_at(g: &G, v: T) -> usize {
pub fn replay(m: &mut M, g: &G, cx: T, v: T, p: T) -> T {
pub fn step(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn waits(m: &mut M, g: &G, cx: T, mut v: T) -> bool {
pub fn whnf(m: &mut M, g: &G, cx: T, v: T) -> T {
use crate::advice::eval as how;
use crate::iota::*;
use crate::prelude::*;
use crate::{code, cof, cube, globals, kan, native};
use store::{cell, set_cell};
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
