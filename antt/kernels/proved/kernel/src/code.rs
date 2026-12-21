





























            &mut m.memo,
            code = choose(m, g, cx, code, regs);
            code = kid(code, 1);
            constant(kid(t, i))
            count,
            cx,
            fetch(regs, kid(t, i))
            kid(f, 0),
            kid(f, 1),
            let r = leaving(&regs, last, s);
            let v = perform(m, g, cx, regs, kind, code);
            MEMO_ENTRY,
            regs.push(v);
            release(m, regs);
            return code;
            return finish(m, tag(t), aux(t), kids);
            return r;
            return r;
            row,
        );
        _ => make(m, regs, t),
        assert!(aux(code) / 16 == regs.len() as u64);
        aux(kid(switch, 4)) as usize,
        by_node(m, g, cx, regs, t)
        code = kid(row, 1);
        constant(kid(t, 0)),
        constant(t)
        DO_APPLY => application(m, g, cx, regs, t, aux(kid(code, 2))),
        DO_CALL => call(m, g, cx, regs, t),
        DO_COPY => fetch(regs, t),
        DO_COUNT => successor(m, g, regs, t),
        DO_FIELD => field(m, g, cx, regs, t),
        DO_FORCE => knot::whnf(m, g, cx, fetch(regs, t)),
        DO_OPERATE => operation(m, g, cx, regs, t),
        DO_THUNK => thunk(m, g, cx, regs, t, aux(kid(code, 2))),
        f
        f
        fetch(regs, kid(last, 0))
        fetch(regs, kid(t, 1)),
        fetch(regs, kid(t, 2)),
        fetch_spine(regs, kid(last, 0), s)
        g,
        how::ran(&mut m.adv, regs.len());
        i += 1;
        i -= 1;
        if how::end_bet(&mut m.adv, note, outer, r) {
        if is_none(row) || how::pauses(&mut m.adv, &m.h, aux(row), t, &kids) {
        if kind >= DO_RETURN {
        if kind_of(last) != DO_TAIL {
        kid(switch, 1),
        kid(switch, 3),
        kids.push(if i < n {
        knot::eval_apply(m, g, cx, f, s)
        known
        let (row, kids) = (entry(m, g, cx, t, 0), fetch_kids(m, &regs, t));
        let kind = kind_of(code);
        let last = proceed(m, g, cx, code, &mut regs);
        let r = call(m, g, cx, regs, t);
        let t = kid(last, 0);
        let v = finish(m, tag(t), aux(t), kids);
        let v = finish(m, tag(t), aux(t), s);
        let v = make(m, regs, t);
        m,
        m,
        mk0(m, NAT, con / PAIR),
        mk0(m, NAT, to as u64 * PAIR + con % PAIR),
        mk2(m, WCLO, 0, f, none())
        new_branch(m, g, cx, switch, id, key, con, to)
        none()
        pattern,
        put(
        put(&mut m.memo, MEMO_BRANCH, cx, switch, id, key, code);
        put(&mut m.memo, MEMO_STUCK, cx, switch, none(), none(), code);
        r
        regs = kids;
        regs[aux(t) as usize]
        release(m, regs);
        return knot::whnf(m, g, cx, v);
        return knot::whnf(m, g, cx, v);
        return known;
        return new_entry(m, g, cx, f, count);
        return none();
        return none();
        return none();
        return otherwise(m, g, cx, switch);
        row
        s.push(fetch(regs, kid(t, i)));
        store::set_cell(&mut m.memo, MEMO_WHNF, cx, v, r);
        }
        }
        }
        }
        } else if kind == DO_SWITCH {
        } else {
        } else {
        });
    (aux(code) % 16) as u8
    );
    );
    );
    assert!(!is_none(r));
    assert!(fixed(f) == 2);
    assert!(tag(t) == APP && len(t) == 3);
    assert!(tag(t) == APP);
    assert!(tag(t) == CON && len(t) == 1);
    assert!(tag(t) == PROJ && len(t) == 1);
    assert!(top(t) == 0);
    branch(m, g, cx, switch, con, regs.len())
    code
    code
    conclude(m, cx, regs, t, r, aux(row), began);
    conclude(m, cx, regs, t, r, site, began);
    fetch(regs, kid(t, 0))
    finish(m, tag(t), aux(t), kids)
    how::begin_branch(&mut m.adv, switch, false);
    how::begin_branch(&mut m.adv, switch, true);
    if !how::is_hot(&mut m.adv, f, n) || !knot::shaped(m, kid(f, 0)) {
    if !how::is_warm(&mut m.adv, eager, f, s) {
    if !is_none(known) {
    if how::end_block(&mut m.adv) {
    if how::end_block(&mut m.adv) {
    if how::end_block(&mut m.adv) {
    if how::end_call(&mut m.adv, site, began) {
    if how::is_remembered(&mut m.adv, &m.h, site, t, &s) {
    if is_none(known) {
    if is_none(r) {
    if is_none(row) {
    if is_none(row) || !how::enters(&mut m.adv, row) {
    if is_none(row) || how::is_remembered(&mut m.adv, &m.h, aux(row), t, &kids) {
    if kind_of(last) == DO_JUMP {
    if outer != 0 {
    if tag(pattern) == tag(f) && aux(pattern) == aux(f) && len(pattern) == len(f) {
    if tag(t) == FVAR {
    if tag(v) != CON && !native::is_literal(v) {
    kids
    kids.push(constant(kid(f, 0)));
    kids.push(constant(kid(f, 1)));
    knot::whnf(m, g, cx, v)
    knot::whnf(m, g, cx, v)
    knot::whnf(m, g, cx, v)
    let (began, mut s) = (how::begin_call(&mut m.adv), Vec::new());
    let (cx, count) = (cof::narrow(cx, 0), mk0(m, NAT, n as u64));
    let (id, key) = (
    let (mut kids, mut i, n) = (buffer(m), 0, fixed(t));
    let (mut kids, mut s) = (buffer(m), Vec::new());
    let (row, kids) = (entry(m, g, cx, t, 0), fetch_kids(m, regs, t));
    let (v, cx) = (fetch(regs, kid(switch, 0)), cof::narrow(cx, 0));
    let began = how::begin_call(&mut m.adv);
    let closure = if is_closure(f) {
    let code = knot::block(m, g, cx, kid(switch, 1), (aux(switch) / 16) as usize);
    let code = knot::block(m, g, cx, state, len(f) + n);
    let code = knot::block(m, g, cx, state, to);
    let con = native::take_apart(m, g, v, regs);
    let f = fetch_spine(regs, t, &mut s);
    let f = knot::execute(m, g, cx, kid(row, 1), kids, &mut s);
    let kids = fetch_kids(m, regs, t);
    let known = get(&m.memo, MEMO_BRANCH, cx, switch, id, key);
    let known = get(&m.memo, MEMO_STUCK, cx, switch, none(), none());
    let mut i = len(t);
    let mut kids = buffer(m);
    let mut regs = buffer(m);
    let mut s = fetch_kids(m, regs, t);
    let n = aux(count) as usize;
    let outer = how::begin_bet(&mut m.adv, note, regs);
    let pattern = finish(m, CON, con, kids);
    let pattern = finish(m, tag(f), aux(f), kids);
    let pattern = kid(row, 0);
    let r = completed(m, g, cx, f, &mut s);
    let r = completed(m, g, cx, f, &mut s);
    let r = knot::execute(m, g, cx, kid(row, 1), regs, s);
    let r = native::at_sight(
    let row = entry(m, g, cx, f, s.len());
    let row = get(&m.memo, MEMO_ENTRY, cx, kid(f, 0), kid(f, 1), count);
    let row = mk2(m, LIST, site, pattern, code);
    let site = how::begin_entry(&mut m.adv, f, n);
    let state = lower::applied(m, pattern, &s);
    let state = lower::placed(
    let t = kid(code, 0);
    let v = if s.len() == 0 {
    let v = make(m, regs, t);
    let v = project(m, fetch(regs, kid(t, 0)), aux(t)).0;
    loop {
    loop {
    make(m, regs, t)
    match kind {
    native::successor(m, g, aux(t), fetch(regs, kid(t, 0)))
    push_all(&mut regs, s);
    push_kids(&mut regs, f, 0, len(f));
    push_registers(m, &mut kids, (aux(switch) / 16) as usize, to);
    push_registers(m, &mut kids, 2, len(f));
    push_registers(m, &mut s, len(f), len(f) + n);
    r
    r
    r
    release(m, s);
    row
    s.truncate(0);
    s.truncate(0);
    start(m, g, cx, closure, s)
    t
    while i < len(t) {
    while i > 1 {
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
    } else {
    } else {
    } else {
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
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// Finding code. The row of an entry is a LIST [pattern, block], whose aux is advice's.
// Instructions.
// SPDX-License-Identifier: Apache-2.0
//! closure's kids and the arguments.
//! Running code (lower.rs). A closure that a task has often entered gets code, a block at a time. Its first registers are the
/// A call that has come to `r` is made as a node only if it is worth remembering.
/// A closure; or its head form, where advice bets that this is needed.
/// The block for a scrutinee that is no constructor.
/// The block for the constructor `con`, whose fields are in the new registers, up to `to`.
/// The head form of a closure.
/// The head of an application, whose arguments are pushed.
/// The next head of a value's text at its arguments; none if it has no code.
/// The row for closures like `f`, at `n` arguments.
/// The values of the kids of a node.
/// Up to an instruction that leaves the entry.
/// What goes on, at the arguments that are pushed.
fn application(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T, site: u64) -> T {
fn branch(m: &mut M, g: &G, cx: T, switch: T, con: u64, to: usize) -> T {
fn by_node(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
fn call(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
fn choose(m: &mut M, g: &G, cx: T, switch: T, regs: &mut Vec<T>) -> T {
fn completed(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
fn conclude(m: &mut M, cx: T, regs: &Vec<T>, t: T, r: T, site: u64, began: u64) {
fn constant(t: T) -> T {
fn entry(m: &mut M, g: &G, cx: T, f: T, n: usize) -> T {
fn fetch(regs: &Vec<T>, t: T) -> T {
fn fetch_kids(m: &mut M, regs: &Vec<T>, t: T) -> Vec<T> {
fn fetch_spine(regs: &Vec<T>, t: T, s: &mut Vec<T>) -> T {
fn field(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
fn kind_of(code: T) -> u8 {
fn leaving(regs: &Vec<T>, last: T, s: &mut Vec<T>) -> T {
fn make(m: &mut M, regs: &Vec<T>, t: T) -> T {
fn new_branch(m: &mut M, g: &G, cx: T, switch: T, id: T, key: T, con: u64, to: usize) -> T {
fn new_entry(m: &mut M, g: &G, cx: T, f: T, count: T) -> T {
fn operation(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
fn otherwise(m: &mut M, g: &G, cx: T, switch: T) -> T {
fn perform(m: &mut M, g: &G, cx: T, regs: &Vec<T>, kind: u8, code: T) -> T {
fn proceed(m: &mut M, g: &G, cx: T, mut code: T, regs: &mut Vec<T>) -> T {
fn start(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
fn successor(m: &mut M, g: &G, regs: &Vec<T>, t: T) -> T {
fn thunk(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T, note: u64) -> T {
pub fn by_code(m: &mut M, g: &G, cx: T, eager: bool, f: T, s: &mut Vec<T>) -> T {
pub fn execute(m: &mut M, g: &G, cx: T, mut code: T, mut regs: Vec<T>, s: &mut Vec<T>) -> T {
use crate::advice::code as how;
use crate::iota::*;
use crate::prelude::*;
use crate::rewrite::*;
use crate::{cof, lower, native};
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
}
}
}
}
}
}
