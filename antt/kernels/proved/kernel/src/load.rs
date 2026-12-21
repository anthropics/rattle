







































            0,
            0,
            assert!(n.a == 2);
            child(made, n.a),
            child(made, n.a),
            child(made, n.b),
            child(made, n.b),
            child(made, n.c),
            child(made, n.c),
            finish(m, CON, pair(n), children(kids, made, 0, &n.xs, 0, 1))
            finish(m, REC, 0, children(kids, made, 0, &n.xs, 1, 2))
            first + 8
            if plan % 2 == 0 { APP } else { CASES },
            kids.push(numbers(m, &n.xs, 2));
            let (phi, u) = boundary(m, made, n.b, &nodes[made.len() - n.b as usize].xs);
            let all = numbers(m, &scalars(&n.xs), 1);
            let kids = buffer(m);
            let mut kids = buffer(m);
            LET,
            low += x % 64 * scale;
            low = 0;
            m,
            m,
            m,
            made,
            mk1(m, STR, 0, all)
            mk3(m, SUB, 0, child(made, n.a), phi, u)
            mk4(m, SPLIT, count, kid(u, 0), kid(u, 1), kid(u, 2), kid(u, 3)),
            nodes,
            out.push(low + lead(x) * scale);
            phi,
            plan / 2,
            scale *= 64;
            scale = 1;
            SUB,
            xs.len()
        (
        (phi, mk0(m, ABORT, count))
        (phi, u)
        (phi, u)
        )
        )
        ),
        ),
        0 => mk0(m, BVAR, n.a),
        0 => numeral(m, &n.xs),
        0,
        0u64,
        1 => constant(m, g, own, told, DEF, n.a, &n.xs),
        1 => mk0(m, CHAR, scalars(&n.xs)[0]),
        10 => mk1(m, PROJ, n.b, child(made, n.a)),
        11 => constant(m, g, own, told, DATA, pair(n), &n.xs),
        12 => {
        13 => constant(m, g, own, told, ELIM, pair(n), &n.xs),
        14 => constant(m, g, own, told, PATHCON, pair(n), &n.xs),
        15 => constant(m, g, own, told, RECORD, n.a, &n.xs),
        16 => mk0(m, DIMT, 0),
        17 => mk0(m, I0, 0),
        18 => mk0(m, I1, 0),
        19 => mk0(m, COFT, 0),
        2 => mk3(
        20 => mk2(m, CEQ, 0, child(made, n.a), child(made, n.b)),
        21 => mk2(m, CAND, 0, child(made, n.a), child(made, n.b)),
        22 => mk2(m, COR, 0, child(made, n.a), child(made, n.b)),
        23 => mk0(m, TOP, 0),
        24 => mk0(m, BOT, 0),
        25 => mk1(m, PRF, 0, child(made, n.a)),
        26 => mk0(m, STAR, 0),
        27 | 28 => mk1(m, LAM, DIMT as u64, child(made, n.a)),
        29 => mk1(m, LAM, COFT as u64, child(made, n.a)),
        3 => mk2(m, THE, 0, child(made, n.a), child(made, n.b)),
        30 => mk2(m, LAMP, 0, child(made, n.a), child(made, n.b)),
        31 => ext(m, child(made, n.a)),
        32 => {
        33 => mk1(m, ELAM, 0, child(made, n.a)),
        34 => ext_app(m, made, &n.xs),
        35 => mk3(
        36 => mk1(m, INS, 0, child(made, n.a)),
        37 => mk1(m, OUTS, 0, child(made, n.a)),
        38 => written_system(m, made, &n.xs),
        39 => plain(m, made, COE, &n.xs, 4),
        4 => leveled(m, told, UNIV, 0, &n.xs),
        40 => plain(m, made, LCOE, &n.xs, 4),
        41 => tcoe(m, made, &n.xs),
        42 => composite(m, made, HCOM, &n.xs),
        43 => plain(m, made, VTY, &n.xs, 4),
        44 => plain(m, made, VIN, &n.xs, 6),
        45 => plain(m, made, VPROJ, &n.xs, 5),
        46 => boxed(m, made, &n.xs),
        47 => composite(m, made, CAP, &n.xs),
        48 => literal(m, n),
        49 => mk0(m, SYM, n.a),
        5 => mk2(m, PI, 0, child(made, n.a), child(made, n.b)),
        50 => spec(m, made, &n.xs),
        6 => mk1(m, LAM, 0, child(made, n.a)),
        8 => record_type(m, made, &n.xs),
        9 => {
        _ => panic!(),
        _ => {
        all_fields(m, made, &c.fields),
        assert!(n.tag == 7 && n.a > 0 && n.b > 0);
        aux(sort),
        build(m, g, own, told, nodes, made, &nodes[made.len()])
        child(made, xs[0]),
        child(made, xs[0]),
        child(made, xs[0]),
        child(made, xs[1]),
        child(made, xs[1]),
        child(made, xs[1]),
        child(made, xs[2]),
        child(made, xs[2]),
        child(made, xs[3]),
        child(made, xs[3]),
        child(made, xs[3]),
        count -= 1;
        crate::globals::type_text(m, g, c);
        first += stride;
        first += stride;
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        i += 2;
        i += 8;
        i += stride;
        i -= 1;
        i -= 1;
        i -= 1;
        i -= 1;
        if first + 8 < xs.len() {
        if x / 64 == 2 {
        indices,
        k -= n.a;
        kid(sort, 0),
        kind,
        let n = &nodes[k as usize];
        let t = planned(m, g, own, told, nodes, &made, plan[made.len()]);
        let x = xs[i];
        limbs.push(limb(xs, i));
        m,
        m,
        made.push(t);
        mk0(m, NAT, arity),
        mk0(m, NAT, arity),
        mk0(m, NAT, c.dims),
        mk0(m, NIL, 0),
        node(m, TUPLE, 0, &children(Vec::new(), made, 0, xs, 1, 1)),
        none()
        numbers(m, &fields.names, 1),
        out.push(child(made, back + xs[first]));
        out.push(con(m, made, &xs[i]));
        out.push(field(m, made, &xs[i]));
        out.push(mk0(m, NAT, l[i + 1]));
        out.push(mk0(m, NAT, xs[i]));
        out.push(mk0(m, PARAM, l[i]));
        out.push(one_level(m, &told[xs[i] as usize]));
        out.push(root(made, k - n.b));
        out.push(root(made, ks[first]));
        out.push(roots(m, made, &xs[i].roots, 0, 1));
        p,
        phi = mk2(m, COR, 0, faces[i], phi);
        phi,
        phi,
        return (mk0(m, BOT, 0), mk0(m, ABORT, 0));
        return (phi, u);
        return mk0(m, NAT, limb(xs, 0));
        return mk1(m, LIST, 0, root(made, f.sort));
        return mk3(m, EXT, 0, kid(inside, 0), kid(inside, 1), kid(inside, 2));
        return t;
        roots(m, made, &c.boundary, 0, 2),
        roots(m, made, &c.boundary, 1, 2),
        roots(m, made, &c.indices, 0, 1),
        roots(m, made, &f.domains, 0, 1),
        roots(m, made, &f.indices, 0, 1),
        roots(m, made, &fields.roots, 0, 1),
        roots(m, made, &params.roots, 0, 1),
        roots(m, made, &params.roots, 0, 1),
        side,
        spine(
        sum = sum * 256 + xs[i];
        t = mk2(m, EAPP, (xs.len() - i - 1) as u64, t, child(made, xs[i]));
        t = mk2(m, PI, 0, fields[i], t);
        t = mk4(m, SPLIT, 0, faces[i], terms[i], phi, t);
        tag(child(made, back + xs[xs.len() - 1])),
        TCOE,
        tube,
        tube,
        universe_at(m, l),
        universe_at(m, l),
        x
        x % 16
        x % 32
        xs.len() as u64 / 2,
        }
        }
        }
        }
        }
        } else {
        } else {
        },
    (phi, t)
    )
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    ];
    arity: u64,
    arity: u64,
    assert!(!is_none(t));
    assert!(faces.len() == terms.len());
    assert!(n.b < PAIR);
    assert!(tag(head) == DATA);
    assert!(tag(inside) == EXT);
    assert!(tag(line) == LAM && len(line) == 1 && tag(sort) == DATA1);
    assert!(xs.len() == count);
    back: u64,
    back: u64,
    c
    cons: &Vec<Con>,
    fields: &Tele,
    finish(m, kind, 0, out)
    finish(m, LEVEL, l[0], out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    finish(m, LIST, 0, out)
    first: usize,
    g: &G,
    g: &G,
    g: &G,
    g: &G,
    id: u64,
    id: u64,
    id: u64,
    if !f.recursive {
    if faces.len() == 0 {
    if kind < DATA || id / PAIR != own {
    if last != SPLIT && last != ABORT {
    if plan == 0 {
    if tag(inside) == SUB {
    if x < 128 {
    if xs.len() != 2 {
    if xs.len() <= 8 {
    if xs.len() == 0 {
    kind: u8,
    l: &Vec<u64>,
    l: &Vec<u64>,
    let (_, side) = rows(m, made, 0, xs, 4, 3, 2);
    let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    let (domains, indices) = (
    let (faces, terms) = (
    let (fields, target, dims) = (
    let (labels, f) = (
    let (labels, fields) = (numbers(m, xs, 2), children(Vec::new(), made, 0, xs, 1, 2));
    let (last, count) = (
    let (mut i, mut sum) = (
    let (mut i, mut t) = (fields.len(), mk0(m, NIL, 0));
    let (mut limbs, mut i) = (Vec::new(), 0);
    let (mut out, mut i) = (buffer(m), 0);
    let (mut out, mut i) = (buffer(m), 0);
    let (mut out, mut i) = (buffer(m), 0);
    let (mut out, mut i) = (buffer(m), 0);
    let (mut out, mut i) = (buffer(m), 0);
    let (mut out, mut i) = (buffer(m), 1);
    let (mut out, mut i, mut low, mut scale) = (Vec::new(), xs.len(), 0u64, 1u64);
    let (mut out, mut k) = (buffer(m), made.len() as u64);
    let (mut phi, mut t) = (faces[i], terms[i]);
    let (mut t, mut i) = (child(made, xs[0]), 1);
    let (n, u, p) = (
    let (n, u, p) = (
    let (p, nil) = (
    let (phi, t) = rows(m, made, 0, xs, 0, 2, 1);
    let (phi, tube) = rows(m, made, 0, xs, 4, 2, 1);
    let (phi, tube) = rows(m, made, 0, xs, 4, 3, 1);
    let (phi, u) = rows(m, made, back, xs, 0, 2, 1);
    let (s, c) = (all_sorts(m, made, sorts), all_cons(m, made, cons));
    let all = numbers(m, &crate::numeral::to_digits(&limbs), 1);
    let c = leveled(m, told, kind, id, xs);
    let faces = children(Vec::new(), made, back, xs, first, width);
    let head = child(made, xs[0]);
    let indices = node(m, TUPLE, 0, &children(Vec::new(), made, 0, xs, 4, 1));
    let kids = [
    let levels = finish(m, LIST, 0, out);
    let levels = mk1(m, LIST, 0, one);
    let line = child(made, xs[2]);
    let mut i = faces.len() - 1;
    let mut made = Vec::with_capacity(nodes.len());
    let mut out = buffer(m);
    let one = one_level(m, l);
    let p = mk1(m, LAM, DIMT as u64, kid(sort, 1));
    let sort = kid(line, 0);
    let t = made[k as usize];
    let terms = children(Vec::new(), made, back, xs, first + place, width);
    m: &mut M,
    m: &mut M,
    m: &mut M,
    m: &mut M,
    m: &mut M,
    m: &mut M,
    m: &mut M,
    made
    made: &Vec<T>,
    made: &Vec<T>,
    made: &Vec<T>,
    made: &Vec<T>,
    made: &Vec<T>,
    made: &Vec<T>,
    match n.a {
    match n.tag {
    mk1(m, BIG, 0, all)
    mk1(m, kind, id, levels)
    mk1(m, UNIV, 0, levels)
    mk2(m, LIST, 1 + f.sort, domains, indices)
    mk2(m, RECTY, 0, labels, t)
    mk3(m, DATA1, aux(head), kid(head, 0), p, nil)
    mk3(m, EXT, aux(inside) + 1, inside, bot, abort)
    mk4(m, SPLIT, 0, phi, t, bot, abort)
    mk5(m, LIST, c.sort, fields, target, dims, faces, terms)
    mk5(m, LIST, id, n, u, p, labels, f)
    mk5(m, LIST, id, n, u, p, s, c)
    mk6(
    mk6(
    mut first: usize,
    mut out: Vec<T>,
    n.a * PAIR + n.b
    n: &Node,
    node(m, BOX, 0, &kids)
    node(m, kind, 0, &children(Vec::new(), made, 0, xs, 0, 1))
    nodes: &Vec<Node>,
    nodes: &Vec<Node>,
    nodes: &Vec<Node>,
    out
    out
    out.push(root(made, k));
    out.reverse();
    out.reverse();
    own: u64,
    own: u64,
    own: u64,
    own: u64,
    params: &Tele,
    params: &Tele,
    place: usize,
    plan: &Vec<usize>,
    plan: usize,
    root(made, made.len() as u64 - c)
    sorts: &Vec<Tele>,
    stride: usize,
    sum
    system(m, &faces, &terms)
    t
    t
    told: &Vec<Vec<u64>>,
    told: &Vec<Vec<u64>>,
    told: &Vec<Vec<u64>>,
    told: &Vec<Vec<u64>>,
    while count > 0 {
    while first < ks.len() {
    while first < xs.len() {
    while i < l.len() {
    while i < xs.len() {
    while i < xs.len() {
    while i < xs.len() {
    while i < xs.len() {
    while i < xs.len() {
    while i < xs.len() {
    while i < xs.len() {
    while i > 0 {
    while i > 0 {
    while i > 0 {
    while i > first {
    while made.len() < nodes.len() {
    width: usize,
    xs: &Vec<u64>,
    xs: &Vec<u64>,
    xs: &Vec<u64>,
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
    } else if plan == 1 {
    } else if tag(u) == ABORT {
    } else if tag(u) == SPLIT {
    } else if x < 224 {
    } else {
    } else {
    } else {
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
) -> (T, T) {
) -> T {
) -> T {
) -> T {
) -> T {
) -> T {
) -> Vec<T> {
) -> Vec<T> {
// Copyright 2026 Anthropic PBC
// Declarations, as decl.rs lays them out.
// SPDX-License-Identifier: Apache-2.0
//! From the nodes of a part to lasting trees. The door has held them to the grammar, so a node of another shape is a fault.
/// Appends the children `xs[first]`, `xs[first + stride]`… of the node that lies `back` behind the next.
/// One more binder over an `ExtBody`, which is built as a SUB, or over an `Ext`.
/// The child at this distance from the node that comes next.
/// The disjunction of the faces, and the system.
/// The LIST of `xs[0]`, `xs[stride]`…
/// The next node, an application, with the `count` last arguments of its spine in one tree.
/// The node of this kind with all of `xs`, which are so many, for its kids.
/// The number in up to eight bytes from `first` on, the lowest first.
/// The same of an extension type. If the last term is itself a system, the tree does not show where the rows end, so their number is its aux.
/// The same of the rows of `width` children from `first` on, with the terms at this place of a row.
/// The table has it, with so many levels, unless it is of the data declaration `own`.
/// The tree of a node that was built.
/// The tree of the next node, `n`, which is no application.
/// The trees of the nodes. `plan` is advice: 0 leaves a node out, 1 builds it, 2k and 2k + 1 make an APP or CASES of k arguments.
/// UTF-8, read from the end.
fn all_cons(m: &mut M, made: &Vec<T>, xs: &Vec<Con>) -> T {
fn all_fields(m: &mut M, made: &Vec<T>, xs: &Vec<Field>) -> T {
fn all_sorts(m: &mut M, made: &Vec<T>, xs: &Vec<Tele>) -> T {
fn boundary(m: &mut M, made: &Vec<T>, back: u64, xs: &Vec<u64>) -> (T, T) {
fn boxed(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
fn build(
fn child(made: &Vec<T>, c: u64) -> T {
fn children(
fn composite(m: &mut M, made: &Vec<T>, kind: u8, xs: &Vec<u64>) -> T {
fn con(m: &mut M, made: &Vec<T>, c: &Con) -> T {
fn constant(
fn ext(m: &mut M, inside: T) -> T {
fn ext_app(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
fn field(m: &mut M, made: &Vec<T>, f: &Field) -> T {
fn lead(x: u64) -> u64 {
fn leveled(m: &mut M, told: &Vec<Vec<u64>>, kind: u8, id: u64, xs: &Vec<u64>) -> T {
fn limb(xs: &Vec<u64>, first: usize) -> u64 {
fn literal(m: &mut M, n: &Node) -> T {
fn numeral(m: &mut M, xs: &Vec<u64>) -> T {
fn one_level(m: &mut M, l: &Vec<u64>) -> T {
fn pair(n: &Node) -> u64 {
fn plain(m: &mut M, made: &Vec<T>, kind: u8, xs: &Vec<u64>, count: usize) -> T {
fn planned(
fn record_type(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
fn roots(m: &mut M, made: &Vec<T>, ks: &Vec<u64>, mut first: usize, stride: usize) -> T {
fn rows(
fn scalars(xs: &Vec<u64>) -> Vec<u64> {
fn spec(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
fn spine(m: &mut M, nodes: &Vec<Node>, made: &Vec<T>, kind: u8, mut count: usize) -> T {
fn tcoe(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
fn universe_at(m: &mut M, l: &Vec<u64>) -> T {
fn written_system(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
pub fn all(
pub fn data(
pub fn numbers(m: &mut M, xs: &Vec<u64>, stride: usize) -> T {
pub fn record(
pub fn root(made: &Vec<T>, k: u64) -> T {
pub fn system(m: &mut M, faces: &Vec<T>, terms: &Vec<T>) -> (T, T) {
use crate::prelude::*;
use crate::wire::{Con, Field, Node, Tele};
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
