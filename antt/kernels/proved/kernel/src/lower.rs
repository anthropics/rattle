















            bind(e, pop(s));
            bind(e, x);
            let x = later(m, e, kid(t, 1));
            push_texts(m, e, t, s);
            return later(m, e, kid(t, 0));
            return later(m, e, t);
            return layer(m, e, t);
            t = kid(t, (k - LAM) as usize);
            t = kid(t, 1);
            t = kid(t, 2);
        (kid(part, at), placed(m, state, part, at, r))
        (operand(m, kind, part), replaced(m, state, part, r))
        add_rule(rules, r, r);
        assert!(tag(f) == PROJ);
        assert!(top(con) == 0);
        assert!(top(r) == 0);
        f
        f
        f = next;
        i -= 1;
        if (k == LAM || k == LAMP) && s.len() > 0 {
        kid(f, 0)
        knot::simple(m, g, cx, rules, f)
        let (said, place) = (note(m, kind, part), mk0(m, NAT, at as u64));
        let con = native::peel(m, g, s[at]);
        let k = tag(t);
        let next = turn(m, g, cx, rules, what, f, s);
        let part = spine(m, APP, f, s, n);
        let r = knot::simple(m, g, cx, rules, kid(f, 0));
        let r = knot::whnf(m, g, cx, v);
        let said = note(m, kind, x);
        let x = operand(m, kind, state);
        outlined(m, part)
        part
        part
        project(m, r, aux(f)).0
        push_back(s, f, 1);
        replace(s, at, con);
        return known;
        return mk3(m, LIST, head, x, none(), said);
        return mk5(m, LIST, head, kid(part, at), state, said, part, place);
        return r;
        return state;
        s.push(later(m, e, kid(t, i)));
        s.truncate(s.len() - n);
        select(m, g, f, s)
        simple_argument(m, g, cx, rules, s, n);
        spine(m, APP, f, s, s.len())
        t = kid(t, how::way(&mut m.adv));
        unwind_value(m, f, s)
        what = how::next_turn(&mut m.adv, g, cx, what, f, next, s);
        }
        } else if how::layered(t) {
        } else if k == APP && !closed(t) {
        } else if k == LET {
        } else if k == THE {
        } else {
    add_rule(rules, v, r);
    assert!(former(f) == CASES);
    assert!(kind < 16);
    assert!(tag(part) == APP);
    f
    if !how::may_move(&mut m.adv) {
    if !is_none(known) {
    if !same(r, v) {
    if how::is_outlined(kind) {
    if k == TURN_HEAD {
    if kind == DO_SWITCH {
    if kind >= DO_RETURN {
    if s.len() == 0 {
    if top(s[at]) == 0 && native::is_literal(s[at]) {
    if top(v) == 0 {
    leave(m, e);
    leave(m, e);
    let (k, n) = ((what % 8) as u8, what / 8);
    let (part, head) = (picked(m, state), n as u64 * 16 + kind as u64);
    let (x, rest) = if kind == DO_COPY {
    let at = how::way(&mut m.adv);
    let at = s.len() - 1 - indices(g, text(f));
    let f = turns(m, g, cx, rules, v, &mut s);
    let kind = how::plan(&mut m.adv, g, cx, state);
    let known = ruled(rules, v);
    let mut e = enter(m, f);
    let mut e = enter(m, f);
    let mut i = len(t);
    let mut rules = Vec::new();
    let mut s = buffer(m);
    let mut what = how::first_turn(f);
    let n = how::noted(&mut m.adv, kind, part);
    let next = knot::block(m, g, cx, rest, n + 1);
    let r = applied(m, f, &s);
    let r = knot::simple(m, g, cx, &mut rules, state);
    let r = register(m, n, how::forces(kind, part, at));
    let r = unwind(m, &mut e, t, s);
    let r = unwind(m, &mut e, text(f), s);
    let said = note(m, kind, x);
    let state = settled(m, g, cx, from);
    let t = iota(m, g, &mut e, text(f), f, s[at], s);
    let to = with_kid(m, part, at, p);
    let v = knot::simple(m, g, cx, rules, s[at]);
    loop {
    mk0(m, NAT, n)
    mk3(m, LIST, head, x, next, said)
    r
    r
    r
    release(m, s);
    replace(s, at, v);
    replaced(m, state, part, to)
    rewritten(m, &rules, r)
    t
    while how::goes_down(&mut m.adv) {
    while i > 1 {
    while what != 0 {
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
    } else if k == TURN_ARGUMENT {
    } else if k == TURN_CALL {
    } else if k == TURN_ENTER {
    } else if k == TURN_SELECT {
    } else if tag(f) == APP {
    } else {
    } else {
    } else {
    } else {
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [part, next instruction, note], or from DO_RETURN on [state, none, note]; DO_SWITCH has [scrutinee, state, note, cases, NAT place].
//! An instruction is a LIST whose aux is its kind plus 16 times the number of registers before it:
//! becomes an instruction, and the register for its result takes its place. So on, up to the end or to cases.
//! Code for a state (rewrite.rs). The state is reduced as far as it goes with its registers unknown. A part that advice picks
/// A block of code, for a state with `n` registers.
/// All who share a part get what it came to.
/// One move of the head `f` at its arguments.
/// The state with `p` for kid `at` of the application `part`.
/// What the state comes to, which is added to the rules.
/// β and lets, until the head is a value.
fn note(m: &mut M, kind: u8, part: T) -> T {
fn operand(m: &mut M, kind: u8, part: T) -> T {
fn picked(m: &mut M, mut t: T) -> T {
fn push_texts(m: &mut M, e: &Env, t: T, s: &mut Vec<T>) {
fn select(m: &mut M, g: &G, f: T, s: &mut Vec<T>) -> T {
fn settled(m: &mut M, g: &G, cx: T, state: T) -> T {
fn simple_argument(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, s: &mut Vec<T>, at: usize) {
fn turn(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, what: usize, f: T, s: &mut Vec<T>) -> T {
fn turns(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, mut f: T, s: &mut Vec<T>) -> T {
fn unwind(m: &mut M, e: &mut Env, mut t: T, s: &mut Vec<T>) -> T {
fn unwind_value(m: &mut M, f: T, s: &mut Vec<T>) -> T {
pub fn applied(m: &mut M, f: T, s: &Vec<T>) -> T {
pub fn block(m: &mut M, g: &G, cx: T, from: T, n: usize) -> T {
pub fn placed(m: &mut M, state: T, part: T, at: usize, p: T) -> T {
pub fn simple(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, v: T) -> T {
use crate::advice::code as how;
use crate::iota::*;
use crate::native;
use crate::prelude::*;
use crate::rewrite::*;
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
