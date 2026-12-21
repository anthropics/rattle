// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code for a state (rewrite.rs). The state is reduced as far as it goes with its registers unknown. A part that advice picks
//! becomes an instruction, and the register for its result takes its place. So on, up to the end or to cases.
//!
//! An instruction is a LIST whose aux is its kind plus 16 times the number of registers before it:
//! [part, next instruction, note], or from DO_RETURN on [state, none, note]; DO_SWITCH has [scrutinee, state, note, cases, NAT place].
use crate::advice::code as how;
use crate::iota::*;
use crate::native;
use crate::prelude::*;
use crate::rewrite::*;

fn push_texts(m: &mut M, e: &Env, t: T, s: &mut Vec<T>) {
    let mut i = len(t);
    while i > 1 {
        i -= 1;
        s.push(later(m, e, kid(t, i)));
    }
}

/// β and lets, until the head is a value.
fn unwind(m: &mut M, e: &mut Env, mut t: T, s: &mut Vec<T>) -> T {
    loop {
        let k = tag(t);
        if (k == LAM || k == LAMP) && s.len() > 0 {
            bind(e, pop(s));
            t = kid(t, (k - LAM) as usize);
        } else if k == LET {
            let x = later(m, e, kid(t, 1));
            bind(e, x);
            t = kid(t, 2);
        } else if k == THE {
            t = kid(t, 1);
        } else if k == APP && !closed(t) {
            push_texts(m, e, t, s);
            return later(m, e, kid(t, 0));
        } else if how::layered(t) {
            return layer(m, e, t);
        } else {
            return later(m, e, t);
        }
    }
}

fn unwind_value(m: &mut M, f: T, s: &mut Vec<T>) -> T {
    let mut e = enter(m, f);
    let r = unwind(m, &mut e, text(f), s);
    leave(m, e);
    r
}

fn simple_argument(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, s: &mut Vec<T>, at: usize) {
    let v = knot::simple(m, g, cx, rules, s[at]);
    replace(s, at, v);
}

fn select(m: &mut M, g: &G, f: T, s: &mut Vec<T>) -> T {
    let at = s.len() - 1 - indices(g, text(f));
    if top(s[at]) == 0 && native::is_literal(s[at]) {
        let con = native::peel(m, g, s[at]);
        assert!(top(con) == 0);
        replace(s, at, con);
    }
    assert!(former(f) == CASES);
    let mut e = enter(m, f);
    let t = iota(m, g, &mut e, text(f), f, s[at], s);
    let r = unwind(m, &mut e, t, s);
    leave(m, e);
    r
}

/// One move of the head `f` at its arguments.
fn turn(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, what: usize, f: T, s: &mut Vec<T>) -> T {
    let (k, n) = ((what % 8) as u8, what / 8);
    if k == TURN_HEAD {
        knot::simple(m, g, cx, rules, f)
    } else if k == TURN_ENTER {
        unwind_value(m, f, s)
    } else if k == TURN_ARGUMENT {
        simple_argument(m, g, cx, rules, s, n);
        f
    } else if k == TURN_SELECT {
        select(m, g, f, s)
    } else if k == TURN_CALL {
        let part = spine(m, APP, f, s, n);
        s.truncate(s.len() - n);
        part
    } else if tag(f) == APP {
        push_back(s, f, 1);
        kid(f, 0)
    } else {
        assert!(tag(f) == PROJ);
        let r = knot::simple(m, g, cx, rules, kid(f, 0));
        project(m, r, aux(f)).0
    }
}

fn turns(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, mut f: T, s: &mut Vec<T>) -> T {
    let mut what = how::first_turn(f);
