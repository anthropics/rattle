





















            gather_kids(m, held, t)
            held.push(t)
            return false;
            return false;
        (is_plain(tag(t)) || is_closure(t) || tag(t) >= BINDERS) && all_shaped(m, t)
        0
        1
        2
        3
        assert!(same(held[at], t));
        aux(t) == 0 && loose(kid(t, 1)) <= 1 && all_shaped(m, t)
        finish(m, tag(t), aux(t), kids)
        how::found_unshaped(&mut m.adv, t);
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        if !knot::shaped(m, kid(t, 0)) {
        if !knot::shaped(m, kid(t, i)) {
        if tag(t) == FVAR {
        k += 1;
        kids.push(knot::rewrite(m, rules, done, kid(t, i)));
        kids.push(knot::text_of(m, held, done, kid(t, i)));
        knot::gather(m, held, kid(t, i));
        let at = how::place_of(held, t);
        out.push(more[i]);
        out.push(register(m, k, false));
        release(m, kids);
        return known;
        return known;
        return mk0(m, BVAR, at as u64);
        return none();
        return t;
        return t;
        return true;
        rewrite_kids(m, rules, done, t)
        shaped_telescope(m, kid(t, 0))
        shaped_telescope(m, kid(t, 1))
        store::put(&mut m.memo, MEMO_SHAPED, none(), t, none(), none(), t);
        t
        t
        t = kid(t, 1);
        || !is_none(store::get(&m.memo, MEMO_SHAPED, none(), t, none(), none()))
        || tag(t) == BVAR
        }
        }
        }
        } else {
    (k >= PRF && k <= THE) || (k >= TUPLE && k <= HCOM) || k == CON || k == REC
    add_rule(&mut rules, from, to);
    add_rule(done, t, r);
    add_rule(done, t, r);
    assert!(same(from, t));
    assert!(tag(t) > FVAR && tag(t) < BINDERS);
    finish(m, tag(t), aux(t), kids)
    finish(m, WCLO, 0, kids)
    how::begin_rewrite(&mut m.adv, rules);
    how::begin_walk(&mut m.adv);
    if !is_none(known) {
    if !is_none(known) {
    if at >= rules.len() {
    if closed(t)
    if how::is_new(&mut m.adv, t) {
    if how::is_untouched(&m.adv, t) {
    if how::unchanged(t, &kids) {
    if tag(t) == FVAR {
    if tag(t) == RECTY {
    if tag(t) == WCLO && aux(t) != 0 {
    if top(t) != 0 && (is_plain(tag(t)) || is_closure(t) && knot::shaped(m, kid(t, 0))) {
    if top(t) == 0 {
    if yes {
    kids.push(knot::text_of(m, &held, &mut done, t));
    kids.push(none());
    knot::gather(m, &mut held, t);
    knot::rewrite(m, rules, &mut done, t)
    let (from, to) = rules[at];
    let (mut held, mut done) = (Vec::new(), Vec::new());
    let (mut kids, mut i) = (buffer(m), fixed(t));
    let (mut kids, mut i) = (buffer(m), fixed(t));
    let at = how::rule_for(rules, t);
    let known = ruled(done, t);
    let known = ruled(done, t);
    let mut done = Vec::new();
    let mut i = 0;
    let mut i = 0;
    let mut i = fixed(t);
    let mut kids = buffer(m);
    let mut rules = Vec::new();
    let next = ruled(rules, t);
    let note = mk0(m, NAT, how::note(forced));
    let r = rewrite_below(m, rules, done, if is_none(next) { t } else { next });
    let r = text_of_kids(m, held, done, t);
    let yes = shaped_node(m, t);
    mk1(m, FVAR, k as u64, note)
    push_all(&mut kids, &held);
    push_kids(&mut kids, t, 0, i);
    push_kids(&mut kids, t, 0, i);
    r
    r
    rewritten(m, &rules, t)
    rules.push((from, to))
    tag(t) == NIL
    to
    true
    while i < len(t) {
    while i < len(t) {
    while i < len(t) {
    while i < len(t) {
    while i < more.len() {
    while k < to {
    while tag(t) == PI {
    yes
    {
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
    } else if is_closure(t) {
    } else if tag(t) == EXT {
    } else if tag(t) == TUPLETY {
    } else if tag(t) >= STATIC {
    } else {
    } else {
    } else {
    } else {
    } else {
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! States of code: values in which a free variable stands for the register of its number. What has none is a constant.
/// `forced` is noted in place of a type, for advice.
/// Appends the registers from `k` up to `to`.
/// Appends the registers of a state.
/// How many kids at the front of a node that binds nothing are no values.
/// The other kids are terms, each of which may be reduced in its place.
/// The state as a text, whose variables have the values `held`.
/// The state as one closure over its registers.
/// The state with the rules applied wherever they may be.
/// The text's variables stand where terms do, so that their values may be reduced in their places.
/// What the rules put for `t`; or none.
fn all_shaped(m: &mut M, t: T) -> bool {
fn gather_kids(m: &mut M, held: &mut Vec<T>, t: T) {
fn rewrite_below(m: &mut M, rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T {
fn rewrite_kids(m: &mut M, rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T {
fn shaped_node(m: &mut M, t: T) -> bool {
fn shaped_telescope(m: &mut M, mut t: T) -> bool {
fn text_of_kids(m: &mut M, held: &Vec<T>, done: &mut Vec<(T, T)>, t: T) -> T {
pub fn add_rule(rules: &mut Vec<(T, T)>, from: T, to: T) {
pub fn fixed(t: T) -> usize {
pub fn gather(m: &mut M, held: &mut Vec<T>, t: T) {
pub fn is_plain(k: u8) -> bool {
pub fn outlined(m: &mut M, t: T) -> T {
pub fn push_all(out: &mut Vec<T>, more: &Vec<T>) {
pub fn push_registers(m: &mut M, out: &mut Vec<T>, mut k: usize, to: usize) {
pub fn register(m: &mut M, k: usize, forced: bool) -> T {
pub fn replaced(m: &mut M, t: T, from: T, to: T) -> T {
pub fn rewrite(m: &mut M, rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T {
pub fn rewritten(m: &mut M, rules: &Vec<(T, T)>, t: T) -> T {
pub fn ruled(rules: &Vec<(T, T)>, t: T) -> T {
pub fn shaped(m: &mut M, t: T) -> bool {
pub fn text_of(m: &mut M, held: &Vec<T>, done: &mut Vec<(T, T)>, t: T) -> T {
use crate::advice::code as how;
use crate::prelude::*;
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
