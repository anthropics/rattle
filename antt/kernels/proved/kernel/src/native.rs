






































            advice::native::search(&mut m.adv, &s, &t);
            assert!(len(call) == 2);
            assert!(len(call) == 2);
            chars::append(&mut s, &t);
            mk0(m, NAT, chars::bytes(&s))
            mk0(m, NAT, chars::find(&s, &t))
            mk0(m, NAT, s.len() as u64)
            on_text(m, g, cx, bound, call)
            push_numbers(s, kid(v, 0), aux(v) as usize);
            r
            return aux(v) == nil && len(v) == 0;
            return false;
            return false;
            return false;
            return false;
            return mk0(m, NAT, 0);
            return none();
            return none();
            return true;
            return v;
            store::put(&mut m.memo, MEMO_NUMERAL, cx, link, none(), none(), n);
            string(m, &s)
        &m.memo,
        0
        _ => false,
        _ => on_two_texts(m, g, cx, bound, call, s),
        _ => panic!(),
        ascend(m, cx, &sucs, end)
        assert!(len(call) == 2);
        assert!(len(call) == 3);
        assert!(tag(v) == STR);
        aux(row)
        BIG => equal_from(kid(a, 0), 0, kid(b, 0), 0),
        end
        has_no_field(m, g, cx, p)
        i += 1;
        i += 1;
        i += 1;
        i -= 1;
        if aux(kid(list, i)) >= 128 {
        if aux(v) != nil + 1 || len(v) != 2 {
        if aux(v) != zero + 1 || len(v) != 1 {
        if aux(v) == zero && len(v) == 0 {
        if i % 16 == 4 {
        if is_none(c) {
        if is_none(r) {
        if is_numeral(v) {
        if j >= len(b) || aux(kid(a, i)) != aux(kid(b, j)) {
        if tag(v) != CON || advice::tick(&mut m.adv, 1) {
        if tag(v) != CON || advice::tick(&mut m.adv, 1) {
        if tag(v) == STR {
        j += 1;
        len(p) == 1 && len(kid(p, 0)) == 0
        let c = as_char(m, g, cx, kid(v, 0));
        let link = sucs[i];
        let n = mk0(m, NAT, aux(v));
        let proof = unit(m);
        let r = on_ascii(m, g, cx, bound, call);
        list,
        MEMO_ASCII,
        mk0(m, CHAR, aux(n))
        mk0(m, NAT, 0)
        mk1(m, CON, con, v)
        n = with_word(m, OP_ADD, n, 1);
        NAT | CHAR => aux(a) == aux(b),
        none()
        none(),
        none(),
        none(),
        on_char(m, g, cx, call)
        on_numerals(m, g, cx, bound, call)
        OP_APPEND => {
        OP_CHAR_AT => char_at(m, g, cx, call, &s),
        OP_COUNT => {
        OP_FIND => {
        OP_LEN => {
        OP_ORDER => mk0(m, CON, bound / 32 * PAIR + chars::compare(&s, &t)),
        OP_SLICE => slice(m, g, cx, call, &s),
        out.push(mk0(m, NAT, aux(v) - 1));
        return 0;
        return a;
        return a;
        return b;
        return c;
        return false;
        return false;
        return first(g, EXT_NAT) + 1;
        return mk0(m, CHAR, aux(kid(kid(v, 0), (aux(v) + aux(a)) as usize)));
        return mk0(m, CON, first(g, EXT_NAT));
        return mk0(m, CON, first(g, EXT_STRING));
        return mk2(m, CON, first(g, EXT_CHAR), n, proof);
        return n;
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return peel_numeral(m, g, v);
        return true;
        return v;
        return v;
        return with_word(m, OP_LOG2, x, 0);
        return x;
        s.push(aux(c));
        s.push(aux(kid(kid(v, 0), (aux(v) + i) as usize)));
        scalars(v);
        sort(m, g, EXT_CHAR)
        sort(m, g, EXT_NAT)
        sort(m, g, EXT_STRING)
        store::put(&mut m.memo, MEMO_ASCII, none(), list, none(), none(), list);
        STR => equal_from(kid(a, 0), aux(a) as usize, kid(b, 0), aux(b) as usize),
        sucs.push(v);
        v
        v
        v = kid(v, 0);
        v = kid(v, 1);
        v = knot::whnf(m, g, cx, v);
        v = recall(m, g, cx, v);
        want(chars::is_scalar(aux(v)), INVALID_LITERAL);
        with_word(m, OP_ADD, kid(v, 0), 1)
        with_word(m, OP_ADD, v, 1)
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
    (found, s)
    )) {
    advice::native::answered(&mut m.adv, kid(call, 0), answer);
    advice::native::arity(binding(g, c))
    advice::native::met(&mut m.adv, ext);
    advice::tick(&mut m.adv, s.len() as u64 / 16);
    advice::tick(&mut m.adv, s.len() as u64 / 16);
    answer
    assert!(bound % 32 != 0);
    assert!(chars::is_scalar(aux(c)));
    assert!(len(call) == 2);
    assert!(len(call) == 3);
    assert!(len(call) == 3);
    assert!(len(call) == 3);
    assert!(len(call) == 4);
    assert!(len(call) == 4);
    assert!(tag(call) == APP);
    assert!(tag(con) == CON);
    assert!(tag(n) == NAT);
    assert!(tag(v) == STR);
    at_numerals(m, bound, x, y)
    at_numerals(m, bound, x, y)
    aux(con)
    aux(row) * PAIR
    chars::all_scalar(&s);
    chars::all_scalar(&s);
    if !found {
    if !found {
    if !is_none(store::get(
    if !is_numeral(x) || !is_numeral(y) {
    if aux(v) >= len(list) as u64 {
    if bound % 32 < 21 || bound % 32 > 22 {
    if bound % 32 == 0 || bound % 32 >= 15 || !advice::native::at_sight(&mut m.adv, c, bound, x, y)
    if bound % 32 == 15 {
    if bound % 32 == 21 {
    if is_below(m, v, 1) {
    if is_none(a) {
    if is_none(a) {
    if is_none(b) {
    if is_none(c) {
    if is_none(known) { v } else { known }
    if is_none(row) || len(kid(c, 0)) != 0 {
    if is_none(row) || tag(v) != CON {
    if is_none(ty) {
    if is_none(x) {
    if is_none(y) || !advice::native::affords(&mut m.adv, bound, x, y) {
    if is_numeral(v) && con == first(g, EXT_NAT) + 1 {
    if is_numeral(v) {
    if is_numeral(v) {
    if is_numeral(v) {
    if op != OP_COMPARE {
    if tag(a) != NAT || aux(a) >= len(kid(v, 0)) as u64 - aux(v) {
    if tag(a) != tag(b) {
    if tag(b) != NAT {
    if tag(c) != DEF {
    if tag(n) == NAT && chars::is_scalar(aux(n)) && is_unit(m, g, cx, kid(v, 1)) {
    if tag(p) == REC {
    if tag(v) != CON {
    if tag(v) != CON || aux(v) != first(g, EXT_CHAR) || len(v) != 2 {
    if tag(v) != STR || !is_ascii(m, kid(v, 0)) {
    if tag(v) == CHAR {
    if tag(v) == CHAR {
    if tag(v) == NAT && aux(v) > 0 {
    if yes {
    j >= len(b)
    let (found, s) = as_text(m, g, cx, kid(call, 1));
    let (found, t) = as_text(m, g, cx, kid(call, 2));
    let a = as_numeral(m, g, cx, kid(call, 2));
    let a = as_numeral(m, g, cx, kid(call, 2));
    let a = as_numeral(m, g, cx, kid(call, 2));
    let answer = if bound % 32 < 16 {
    let b = as_numeral(m, g, cx, kid(call, 3));
    let b = as_numeral(m, g, cx, kid(call, 3));
    let bound = binding(g, c);
    let bound = binding(g, kid(call, 0));
    let c = as_char(m, g, cx, kid(call, 1));
    let c = chars::char_at(m, s, a);
    let c = mk0(m, CHAR, aux(kid(list, aux(v) as usize)));
    let con = if tag(v) == CON { v } else { peel(m, g, v) };
    let end = descend(m, g, cx, v, &mut sucs);
    let found = gather(m, g, cx, v, &mut s);
    let known = store::get(&m.memo, MEMO_NUMERAL, cx, v, none(), none());
    let labels = mk0(m, LIST, 0);
    let less = with_word(m, OP_SUB, v, 1);
    let levels = mk0(m, LIST, 0);
    let list = kid(v, 0);
    let list = list_of(m, s);
    let mut i = 0;
    let mut i = sucs.len();
    let mut s = Vec::new();
    let mut s = Vec::new();
    let mut s = Vec::new();
    let mut sucs = buffer(m);
    let n = arith(m, op, x, y);
    let n = as_numeral(m, g, cx, kid(v, 0));
    let n = if is_none(end) {
    let nil = first(g, EXT_STRING);
    let op = (bound % 32) as u8;
    let p = knot::whnf(m, g, cx, p);
    let rest = mk1(m, STR, aux(v) + 1, list);
    let row = globals::find(g, APP, aux(c));
    let row = globals::find(g, NAT, ext);
    let row = globals::find(g, NAT, EXT_NAT);
    let s = window(v, aux(a), aux(b));
    let t = chars::slice(m, s, a, b);
    let ty = data::record_type(m, g, cx, ty);
    let ty = knot::type_of(m, g, cx, p);
    let ty = knot::whnf(m, g, cx, ty);
    let v = knot::whnf(m, g, cx, kid(call, 1));
    let v = knot::whnf(m, g, cx, v);
    let v = knot::whnf(m, g, cx, v);
    let v = knot::whnf(m, g, cx, v);
    let x = as_numeral(m, g, cx, kid(call, 1));
    let y = as_numeral(m, g, cx, kid(call, 2));
    let yes = all_ascii(list);
    let zero = first(g, EXT_NAT);
    loop {
    loop {
    match (bound % 32) as u8 {
    match (bound % 32) as u8 {
    match tag(a) {
    mk0(m, CHAR, c)
    mk0(m, CON, bound / 32 * PAIR + aux(n))
    mk0(m, NAT, chars::width(aux(c)))
    mk1(m, CON, first(g, EXT_NAT) + 1, less)
    mk1(m, DATA, first(g, ext), levels)
    mk1(m, REC, 0, labels)
    mk1(m, STR, 0, list)
    mk2(m, CON, first(g, EXT_STRING) + 1, c, rest)
    n
    n
    push_kids(out, con, 0, len(con));
    push_numbers(&mut s, kid(v, 0), aux(v) as usize);
    release(m, sucs);
    s
    s
    string(m, &s)
    string(m, &t)
    tag(ty) == RECTY && len(kid(ty, 0)) == 0
    tag(v) == NAT || tag(v) == BIG || tag(v) == CHAR || tag(v) == STR
    true
    want(!is_none(row), INVALID_LITERAL);
    while i < len(a) {
    while i < len(list) {
    while i < to && i < len(kid(v, 0)) as u64 - aux(v) {
    while i > 0 {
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
    } else if aux(v) == aux(row) * PAIR && len(v) == 0 {
    } else if aux(v) == aux(row) * PAIR + 1 && len(v) == 1 && tag(kid(v, 0)) == NAT {
    } else if bound % 32 == 16 {
    } else if tag(v) == CHAR {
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
#[expect(unused_variables)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Literals, and the operations on them. bind.rs has checked that each bound definition computes its operation.
/// `char_at` or `slice` of a literal in ASCII, which is not read from its start; else none.
/// Down a run of `suc`, which are pushed: the numeral at its end, or none.
/// How many arguments the DEF takes as an operation; 0 if it is none.
/// It is the record with no field.
/// Its type is seen to be a record type with no field.
/// NAT, BIG, CHAR or STR.
/// The answer of `c x y`, if `c` is an operation, the two are numerals, and it costs next to nothing; else none.
/// The answer of an operation at just its arguments (one flat APP), which are forced; or none.
/// The aux of the CON that a CON or a literal is, whose fields are pushed.
/// The aux of the first constructor of an extension's sort, which is bound.
/// The CHAR that a value computes to, or none.
/// The characters of a STR from the one at `i` up to the one at `to`.
/// The CON that a literal is.
/// The CON with this aux and one field; a numeral if it is `suc` of one.
/// The head form, or the numeral that it was found to be.
/// The NAT that a CON is, if it is `zero`, or `suc` of a NAT; else the CON.
/// The numeral that a value computes to, or none.
/// The type of a literal that is written, which is checked.
/// Two literals.
/// Up again. Some of a long run are remembered, so that it is not gone through twice.
/// What is bound to a constant: 0, or the operation plus 32 times the id of the type of orderings.
/// Whether a value computes to a text, and its scalar values.
fn all_ascii(list: T) -> bool {
fn as_char(m: &mut M, g: &G, cx: T, v: T) -> T {
fn as_numeral(m: &mut M, g: &G, cx: T, v: T) -> T {
fn as_text(m: &mut M, g: &G, cx: T, v: T) -> (bool, Vec<u64>) {
fn ascend(m: &mut M, cx: T, sucs: &Vec<T>, mut n: T) -> T {
fn at_numerals(m: &mut M, bound: u64, x: T, y: T) -> T {
fn char_at(m: &mut M, g: &G, cx: T, call: T, s: &Vec<u64>) -> T {
fn descend(m: &mut M, g: &G, cx: T, mut v: T, sucs: &mut Vec<T>) -> T {
fn equal_from(a: T, mut i: usize, b: T, mut j: usize) -> bool {
fn gather(m: &mut M, g: &G, cx: T, mut v: T, s: &mut Vec<u64>) -> bool {
fn has_no_field(m: &mut M, g: &G, cx: T, p: T) -> bool {
fn is_ascii(m: &mut M, list: T) -> bool {
fn is_unit(m: &mut M, g: &G, cx: T, p: T) -> bool {
fn on_ascii(m: &mut M, g: &G, cx: T, bound: u64, call: T) -> T {
fn on_char(m: &mut M, g: &G, cx: T, call: T) -> T {
fn on_numerals(m: &mut M, g: &G, cx: T, bound: u64, call: T) -> T {
fn on_text(m: &mut M, g: &G, cx: T, bound: u64, call: T) -> T {
fn on_two_texts(m: &mut M, g: &G, cx: T, bound: u64, call: T, mut s: Vec<u64>) -> T {
fn peel_numeral(m: &mut M, g: &G, v: T) -> T {
fn recall(m: &mut M, g: &G, cx: T, v: T) -> T {
fn scalars(v: T) -> Vec<u64> {
fn slice(m: &mut M, g: &G, cx: T, call: T, s: &Vec<u64>) -> T {
fn sort(m: &mut M, g: &G, ext: u64) -> T {
fn string(m: &mut M, s: &Vec<u64>) -> T {
fn window(v: T, mut i: u64, to: u64) -> Vec<u64> {
pub fn arity(g: &G, c: T) -> usize {
pub fn at_sight(m: &mut M, g: &G, c: T, x: T, y: T) -> T {
pub fn binding(g: &G, c: T) -> u64 {
pub fn equal(a: T, b: T) -> bool {
pub fn first(g: &G, ext: u64) -> u64 {
pub fn fold(m: &mut M, g: &G, v: T) -> T {
pub fn infer(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn is_literal(v: T) -> bool {
pub fn operate(m: &mut M, g: &G, cx: T, call: T) -> T {
pub fn peel(m: &mut M, g: &G, v: T) -> T {
pub fn successor(m: &mut M, g: &G, con: u64, v: T) -> T {
pub fn take_apart(m: &mut M, g: &G, v: T, out: &mut Vec<T>) -> u64 {
pub fn unit(m: &mut M) -> T {
use crate::numeral::*;
use crate::prelude::*;
use crate::{chars, data, globals};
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
