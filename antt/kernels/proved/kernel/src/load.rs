// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the nodes of a part to lasting trees. The door has held them to the grammar, so a node of another shape is a fault.
use crate::prelude::*;
use crate::wire::{Con, Field, Node, Tele};

/// The tree of a node that was built.
#[inline(always)]
pub fn root(made: &Vec<T>, k: u64) -> T {
    let t = made[k as usize];
    assert!(!is_none(t));
    t
}

/// The child at this distance from the node that comes next.
#[inline(always)]
fn child(made: &Vec<T>, c: u64) -> T {
    root(made, made.len() as u64 - c)
}

/// Appends the children `xs[first]`, `xs[first + stride]`… of the node that lies `back` behind the next.
fn children(
    mut out: Vec<T>,
    made: &Vec<T>,
    back: u64,
    xs: &Vec<u64>,
    mut first: usize,
    stride: usize,
) -> Vec<T> {
    while first < xs.len() {
        out.push(child(made, back + xs[first]));
        first += stride;
    }
    out
}

/// The LIST of `xs[0]`, `xs[stride]`…
pub fn numbers(m: &mut M, xs: &Vec<u64>, stride: usize) -> T {
    let (mut out, mut i) = (buffer(m), 0);
    while i < xs.len() {
        out.push(mk0(m, NAT, xs[i]));
        i += stride;
    }
    finish(m, LIST, 0, out)
}

fn one_level(m: &mut M, l: &Vec<u64>) -> T {
    let (mut out, mut i) = (buffer(m), 1);
    while i < l.len() {
        out.push(mk0(m, PARAM, l[i]));
        out.push(mk0(m, NAT, l[i + 1]));
        i += 2;
    }
    finish(m, LEVEL, l[0], out)
}

fn leveled(m: &mut M, told: &Vec<Vec<u64>>, kind: u8, id: u64, xs: &Vec<u64>) -> T {
    let (mut out, mut i) = (buffer(m), 0);
    while i < xs.len() {
        out.push(one_level(m, &told[xs[i] as usize]));
        i += 1;
    }
    let levels = finish(m, LIST, 0, out);
    mk1(m, kind, id, levels)
}

/// The table has it, with so many levels, unless it is of the data declaration `own`.
fn constant(
    m: &mut M,
    g: &G,
    own: u64,
    told: &Vec<Vec<u64>>,
    kind: u8,
    id: u64,
    xs: &Vec<u64>,
) -> T {
    let c = leveled(m, told, kind, id, xs);
    if kind < DATA || id / PAIR != own {
        crate::globals::type_text(m, g, c);
    }
    c
}

#[inline(always)]
fn pair(n: &Node) -> u64 {
    assert!(n.b < PAIR);
    n.a * PAIR + n.b
}

/// The next node, an application, with the `count` last arguments of its spine in one tree.
fn spine(m: &mut M, nodes: &Vec<Node>, made: &Vec<T>, kind: u8, mut count: usize) -> T {
    let (mut out, mut k) = (buffer(m), made.len() as u64);
    while count > 0 {
        let n = &nodes[k as usize];
        assert!(n.tag == 7 && n.a > 0 && n.b > 0);
        out.push(root(made, k - n.b));
        k -= n.a;
        count -= 1;
    }
    out.push(root(made, k));
    out.reverse();
    finish(m, kind, 0, out)
}

/// The disjunction of the faces, and the system.
pub fn system(m: &mut M, faces: &Vec<T>, terms: &Vec<T>) -> (T, T) {
    assert!(faces.len() == terms.len());
    if faces.len() == 0 {
        return (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    }
    let mut i = faces.len() - 1;
    let (mut phi, mut t) = (faces[i], terms[i]);
    while i > 0 {
        i -= 1;
        t = mk4(m, SPLIT, 0, faces[i], terms[i], phi, t);
        phi = mk2(m, COR, 0, faces[i], phi);
    }
    (phi, t)
}

/// The same of the rows of `width` children from `first` on, with the terms at this place of a row.
fn rows(
    m: &mut M,
    made: &Vec<T>,
    back: u64,
    xs: &Vec<u64>,
    first: usize,
    width: usize,
    place: usize,
) -> (T, T) {
    let faces = children(Vec::new(), made, back, xs, first, width);
    let terms = children(Vec::new(), made, back, xs, first + place, width);
    system(m, &faces, &terms)
}

/// The same of an extension type. If the last term is itself a system, the tree does not show where the rows end, so their number is its aux.
fn boundary(m: &mut M, made: &Vec<T>, back: u64, xs: &Vec<u64>) -> (T, T) {
    let (phi, u) = rows(m, made, back, xs, 0, 2, 1);
    if xs.len() == 0 {
        return (phi, u);
    }
    let (last, count) = (
        tag(child(made, back + xs[xs.len() - 1])),
        xs.len() as u64 / 2,
    );
    if last != SPLIT && last != ABORT {
        (phi, u)
    } else if tag(u) == SPLIT {
        (
            phi,
            mk4(m, SPLIT, count, kid(u, 0), kid(u, 1), kid(u, 2), kid(u, 3)),
        )
    } else if tag(u) == ABORT {
        (phi, mk0(m, ABORT, count))
    } else {
        (phi, u)
    }
}

fn written_system(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (phi, t) = rows(m, made, 0, xs, 0, 2, 1);
    if xs.len() != 2 {
        return t;
    }
    let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    mk4(m, SPLIT, 0, phi, t, bot, abort)
}

/// The node of this kind with all of `xs`, which are so many, for its kids.
fn plain(m: &mut M, made: &Vec<T>, kind: u8, xs: &Vec<u64>, count: usize) -> T {
    assert!(xs.len() == count);
    node(m, kind, 0, &children(Vec::new(), made, 0, xs, 0, 1))
}

fn record_type(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (labels, fields) = (numbers(m, xs, 2), children(Vec::new(), made, 0, xs, 1, 2));
    let (mut i, mut t) = (fields.len(), mk0(m, NIL, 0));
    while i > 0 {
        i -= 1;
        t = mk2(m, PI, 0, fields[i], t);
    }
    mk2(m, RECTY, 0, labels, t)
}

fn ext_app(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (mut t, mut i) = (child(made, xs[0]), 1);
    while i < xs.len() {
        t = mk2(m, EAPP, (xs.len() - i - 1) as u64, t, child(made, xs[i]));
        i += 1;
    }
    t
}

/// One more binder over an `ExtBody`, which is built as a SUB, or over an `Ext`.
fn ext(m: &mut M, inside: T) -> T {
    if tag(inside) == SUB {
        return mk3(m, EXT, 0, kid(inside, 0), kid(inside, 1), kid(inside, 2));
    }
    assert!(tag(inside) == EXT);
    let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    mk3(m, EXT, aux(inside) + 1, inside, bot, abort)
}

fn spec(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let head = child(made, xs[0]);
    assert!(tag(head) == DATA);
    let (p, nil) = (
        node(m, TUPLE, 0, &children(Vec::new(), made, 0, xs, 1, 1)),
        mk0(m, NIL, 0),
    );
    mk3(m, DATA1, aux(head), kid(head, 0), p, nil)
}

fn tcoe(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let line = child(made, xs[2]);
    let sort = kid(line, 0);
    assert!(tag(line) == LAM && len(line) == 1 && tag(sort) == DATA1);
    let p = mk1(m, LAM, DIMT as u64, kid(sort, 1));
    let indices = node(m, TUPLE, 0, &children(Vec::new(), made, 0, xs, 4, 1));
    mk6(
        m,
        TCOE,
        aux(sort),
        kid(sort, 0),
        child(made, xs[0]),
        child(made, xs[1]),
        p,
        indices,
        child(made, xs[3]),
    )
}

fn composite(m: &mut M, made: &Vec<T>, kind: u8, xs: &Vec<u64>) -> T {
    let (phi, tube) = rows(m, made, 0, xs, 4, 2, 1);
    mk6(
        m,
        kind,
        0,
        child(made, xs[0]),
        child(made, xs[1]),
        child(made, xs[2]),
        phi,
        tube,
        child(made, xs[3]),
    )
}

fn boxed(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (phi, tube) = rows(m, made, 0, xs, 4, 3, 1);
    let (_, side) = rows(m, made, 0, xs, 4, 3, 2);
    let kids = [
        child(made, xs[0]),
        child(made, xs[1]),
        child(made, xs[2]),
        phi,
        tube,
        side,
        child(made, xs[3]),
    ];
    node(m, BOX, 0, &kids)
}

/// The number in up to eight bytes from `first` on, the lowest first.
fn limb(xs: &Vec<u64>, first: usize) -> u64 {
    let (mut i, mut sum) = (
        if first + 8 < xs.len() {
            first + 8
        } else {
            xs.len()
        },
        0u64,
    );
    while i > first {
        i -= 1;
        sum = sum * 256 + xs[i];
    }
    sum
}

fn numeral(m: &mut M, xs: &Vec<u64>) -> T {
    if xs.len() <= 8 {
        return mk0(m, NAT, limb(xs, 0));
    }
    let (mut limbs, mut i) = (Vec::new(), 0);
    while i < xs.len() {
