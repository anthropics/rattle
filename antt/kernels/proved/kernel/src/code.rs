// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Running code (lower.rs). A closure that a task has often entered gets code, a block at a time. Its first registers are the
//! closure's kids and the arguments.
use crate::advice::code as how;
use crate::iota::*;
use crate::prelude::*;
use crate::rewrite::*;
use crate::{cof, lower, native};
use store::{get, put};

#[inline(always)]
fn constant(t: T) -> T {
    assert!(top(t) == 0);
    t
}

#[inline(always)]
fn fetch(regs: &Vec<T>, t: T) -> T {
    if tag(t) == FVAR {
        regs[aux(t) as usize]
    } else {
        constant(t)
    }
}

/// The values of the kids of a node.
#[inline(always)]
fn fetch_kids(m: &mut M, regs: &Vec<T>, t: T) -> Vec<T> {
    let (mut kids, mut i, n) = (buffer(m), 0, fixed(t));
    while i < len(t) {
        kids.push(if i < n {
            constant(kid(t, i))
        } else {
            fetch(regs, kid(t, i))
        });
        i += 1;
    }
    kids
}

#[inline(never)]
fn make(m: &mut M, regs: &Vec<T>, t: T) -> T {
    let kids = fetch_kids(m, regs, t);
    finish(m, tag(t), aux(t), kids)
}

/// The head of an application, whose arguments are pushed.
#[inline(always)]
fn fetch_spine(regs: &Vec<T>, t: T, s: &mut Vec<T>) -> T {
    assert!(tag(t) == APP);
    let mut i = len(t);
    while i > 1 {
        i -= 1;
        s.push(fetch(regs, kid(t, i)));
    }
    fetch(regs, kid(t, 0))
}

// Finding code. The row of an entry is a LIST [pattern, block], whose aux is advice's.

/// The row for closures like `f`, at `n` arguments.
#[inline(never)]
fn new_entry(m: &mut M, g: &G, cx: T, f: T, count: T) -> T {
    let n = aux(count) as usize;
    if !how::is_hot(&mut m.adv, f, n) || !knot::shaped(m, kid(f, 0)) {
        return none();
    }
    assert!(fixed(f) == 2);
    let (mut kids, mut s) = (buffer(m), Vec::new());
    kids.push(constant(kid(f, 0)));
    kids.push(constant(kid(f, 1)));
    push_registers(m, &mut kids, 2, len(f));
    let pattern = finish(m, tag(f), aux(f), kids);
    push_registers(m, &mut s, len(f), len(f) + n);
    let state = lower::applied(m, pattern, &s);
    let site = how::begin_entry(&mut m.adv, f, n);
    let code = knot::block(m, g, cx, state, len(f) + n);
    let row = mk2(m, LIST, site, pattern, code);
    if how::end_block(&mut m.adv) {
        put(
            &mut m.memo,
            MEMO_ENTRY,
            cx,
            kid(f, 0),
            kid(f, 1),
            count,
            row,
        );
    }
    row
}

#[inline(always)]
fn entry(m: &mut M, g: &G, cx: T, f: T, n: usize) -> T {
    let (cx, count) = (cof::narrow(cx, 0), mk0(m, NAT, n as u64));
    let row = get(&m.memo, MEMO_ENTRY, cx, kid(f, 0), kid(f, 1), count);
    if is_none(row) {
        return new_entry(m, g, cx, f, count);
    }
    let pattern = kid(row, 0);
    if tag(pattern) == tag(f) && aux(pattern) == aux(f) && len(pattern) == len(f) {
        row
    } else {
        none()
    }
}

#[inline(never)]
fn new_branch(m: &mut M, g: &G, cx: T, switch: T, id: T, key: T, con: u64, to: usize) -> T {
    let mut kids = buffer(m);
    push_registers(m, &mut kids, (aux(switch) / 16) as usize, to);
    let pattern = finish(m, CON, con, kids);
    let state = lower::placed(
        m,
        kid(switch, 1),
        kid(switch, 3),
        aux(kid(switch, 4)) as usize,
        pattern,
    );
    how::begin_branch(&mut m.adv, switch, false);
    let code = knot::block(m, g, cx, state, to);
    if how::end_block(&mut m.adv) {
        put(&mut m.memo, MEMO_BRANCH, cx, switch, id, key, code);
    }
    code
}

/// The block for the constructor `con`, whose fields are in the new registers, up to `to`.
#[inline(always)]
fn branch(m: &mut M, g: &G, cx: T, switch: T, con: u64, to: usize) -> T {
    let (id, key) = (
        mk0(m, NAT, con / PAIR),
        mk0(m, NAT, to as u64 * PAIR + con % PAIR),
    );
    let known = get(&m.memo, MEMO_BRANCH, cx, switch, id, key);
    if is_none(known) {
        new_branch(m, g, cx, switch, id, key, con, to)
    } else {
        known
    }
}

/// The block for a scrutinee that is no constructor.
#[inline(never)]
fn otherwise(m: &mut M, g: &G, cx: T, switch: T) -> T {
    let known = get(&m.memo, MEMO_STUCK, cx, switch, none(), none());
    if !is_none(known) {
        return known;
    }
    how::begin_branch(&mut m.adv, switch, true);
    let code = knot::block(m, g, cx, kid(switch, 1), (aux(switch) / 16) as usize);
    if how::end_block(&mut m.adv) {
        put(&mut m.memo, MEMO_STUCK, cx, switch, none(), none(), code);
    }
    code
}

#[inline(always)]
fn choose(m: &mut M, g: &G, cx: T, switch: T, regs: &mut Vec<T>) -> T {
    let (v, cx) = (fetch(regs, kid(switch, 0)), cof::narrow(cx, 0));
    if tag(v) != CON && !native::is_literal(v) {
        return otherwise(m, g, cx, switch);
    }
    let con = native::take_apart(m, g, v, regs);
    branch(m, g, cx, switch, con, regs.len())
}

// Instructions.

#[inline(always)]
fn kind_of(code: T) -> u8 {
    (aux(code) % 16) as u8
}

#[inline(always)]
fn completed(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
    let v = if s.len() == 0 {
        f
    } else {
        knot::eval_apply(m, g, cx, f, s)
    };
    knot::whnf(m, g, cx, v)
