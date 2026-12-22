







































            a: 0,
            a: 0,
            a: 0,
            a: 0,
            a: extension(b, pos),
            a: uint(b, pos),
            a: uint(b, pos),
            all_cons(known, b, pos),
            arity: 0,
            b: 0,
            b: 0,
            b: 0,
            b: 0,
            b: 0,
            b: told_name(known, b, pos, told),
            b: uint(b, pos),
            bare(uint(b, pos), body)
            bare(uint(b, pos), body)
            body: Body::Gift(uint(b, pos)),
            c: 0,
            c: 0,
            c: 0,
            c: 0,
            c: 0,
            c: 0,
            c: 0,
            domains: Vec::new(),
            id,
            indices: Vec::new(),
            let body = Body::BindOp(extension(b, pos), uint(b, pos));
            let body = Body::BindSort(extension(b, pos));
            level(b, pos),
            nodes,
            recursive: false,
            return false;
            sort: uint(b, pos),
            tag,
            tag,
            tag,
            tag,
            tag,
            tag,
            tag,
            tele(known, b, pos),
            teles(known, b, pos),
            trusted,
            xs: labeled(known, b, pos, told),
            xs: list(b, pos),
            xs: list(b, pos),
            xs: payload(b, pos),
            xs: told_levels(b, pos, told, 1),
            xs: uints(b, pos, Vec::new(), 4),
            xs: Vec::new(),
        ),
        0
        0
        0 => bare(uint(b, pos), Body::BuiltIn(text(b, pos))),
        0 | 25 | 36 | 37 | 49 => short(b, pos, tag, 1),
        1
        1
        1 => definition(b, pos),
        1 | 15 => reference(known, b, pos, told, tag, 1),
        1 | 2 | 3 | 4 => item(known, b, pos, told, false, tag),
        10 => Node {
        11 | 13 | 14 => reference(known, b, pos, told, tag, 2),
        12 => Node {
        16 | 17 | 18 | 19 | 23 | 24 | 26 => short(b, pos, tag, 0),
        17 | 18 | 19 | 20 => item(known, b, pos, told, true, tag - 16),
        2
        2 => binder(known, b, pos, told, tag, 3),
        2 => Body::Data(
        3 | 7 | 20 | 21 | 22 | 30 | 32 => short(b, pos, tag, 2),
        34 | 38 | 41 | 42 | 44 | 45 | 46 | 47 | 50 => Node {
        35 => short(b, pos, tag, 3),
        39 | 40 | 43 => Node {
        4 => Node {
        48 => Node {
        5 => binder(known, b, pos, told, tag, 2),
        5 => judgment(known, b, pos, told),
        6 => {
        6 | 27 | 28 | 29 | 31 | 33 => binder(known, b, pos, told, tag, 1),
        7 => {
        8 => bare(uint(b, pos), Body::NoGift),
        8 | 9 => Node {
        _ => Body::Record(level(b, pos), tele(known, b, pos), tele(known, b, pos)),
        _ => no!(NO_FRAME),
        _ => no!(NO_FRAME),
        a: x,
        all_nodes(known, b, pos, told),
        arity,
        arity,
        arity: 0,
        assert!(is(name, &advice::door::spelling(known, n)));
        b: y,
        body,
        body,
        body: Body::Judge(first, kind, terms),
        boundary: list(b, pos),
        byte(b, pos),
        c: z,
        dims: texts(b, pos),
        domains: tele(known, b, pos).roots,
        fields: all_fields(known, b, pos),
        i += 1;
        id,
        id,
        id: 0,
        if x[i] != y[i] {
        indices: list(b, pos),
        indices: list(b, pos),
        let n = advice::door::number(known, name);
        list(b, pos),
        n + 2
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        n -= 1;
        names.push(label(known, &text(b, pos)));
        nodes,
        nodes,
        nodes: Vec::new(),
        out.push(byte(b, pos) as u64);
        out.push(byte(b, pos));
        out.push(con(known, b, pos));
        out.push(field(known, b, pos));
        out.push(one_node(known, b, pos, told));
        out.push(tele(known, b, pos));
        out.push(told_level(b, pos, told));
        out.push(told_name(known, b, pos, told));
        out.push(uint(b, pos));
        out.push(uint(b, pos));
        recursive: true,
        return false;
        return Field {
        return Part {
        roots.push(uint(b, pos));
        scale *= 128;
        sort: uint(b, pos),
        sort: uint(b, pos),
        sum += (x - 128) * scale;
        tag,
        text(b, pos);
        texts(b, pos),
        told.levels.push(level(b, pos));
        told.names.push(label(known, &text(b, pos)));
        trusted,
        trusted: false,
        trusted: false,
        want(is(&name, &[115, 116, 114, 105, 110, 103]), NO_FRAME);
        x = byte(b, pos) as u64;
        xs: Vec::new(),
        }
        }
        }
        },
        },
        },
        },
        },
        },
        },
        };
        };
    );
    *pos += 1;
    /// extension
    /// extension, operation
    /// how many level parameters
    /// name
    /// universe, parameters, fields
    /// universe, parameters, sorts, constructors
    /// what to unfold first, kind, terms
    /// where the rank stands, kind, type, body or 0
    BindOp(u64, u64),
    BindSort(u64),
    Body::Def(rank, kind, ty, if kind == 0 { uint(b, pos) } else { 0 })
    BuiltIn(Vec<u8>),
    Con {
    count
    Data(Vec<u64>, Tele, Vec<Tele>, Vec<Con>),
    Def(usize, u8, u64, u64),
    Field {
    Gift(u64),
    if is(&name, &[110, 97, 116]) {
    if is(name, &[48]) {
    if kind == 0 {
    if place == told.names.len() {
    if place as usize == told.levels.len() {
    if tag == 4 {
    if x.len() != y.len() {
    it
    it.xs = told_levels(b, pos, told, count);
    Judge(Vec<u64>, u8, Vec<u64>),
    let (id, nodes) = (uint(b, pos), all_nodes(known, b, pos, told));
    let (kind, ty) = (byte(b, pos), uint(b, pos));
    let (mut n, mut names, mut roots) = (uint(b, pos), Vec::new(), Vec::new());
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    let (mut sum, mut scale) = (0u64, 1u64);
    let (nodes, first, arity, kind) = (
    let arity = texts(b, pos);
    let body = match tag {
    let count = uint(b, pos);
    let count = uint(b, pos);
    let kind = byte(b, pos);
    let mut i = 0;
    let mut it = short(b, pos, tag, n);
    let mut n = count;
    let mut n = uint(b, pos);
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::with_capacity(n as usize);
    let mut x = byte(b, pos) as u64;
    let n = uint(b, pos);
    let name = text(b, pos);
    let pairs = uint(b, pos);
    let place = uint(b, pos) as usize;
    let place = uint(b, pos);
    let rank = *pos;
    let tag = byte(b, pos);
    let tag = byte(b, pos);
    let terms = uints(b, pos, Vec::new(), if kind == 2 { 3 } else { 2 });
    let x = b[*pos];
    let x = if n > 0 { uint(b, pos) } else { 0 };
    let y = if n > 1 { uint(b, pos) } else { 0 };
    let z = if n > 2 { uint(b, pos) } else { 0 };
    match tag {
    match tag {
    Node {
    NoGift,
    out
    out
    out
    out
    out
    out
    out
    out
    out
    out.push(uint(b, pos));
    Part {
    Part {
    Part {
    place
    pub a: u64,
    pub arity: u64,
    pub b: u64,
    pub body: Body,
    pub boundary: Vec<u64>,
    pub c: u64,
    pub dims: u64,
    pub domains: Vec<u64>,
    pub fields: Vec<Field>,
    pub id: u64,
    pub indices: Vec<u64>,
    pub indices: Vec<u64>,
    pub levels: Vec<Vec<u64>>,
    pub names: Vec<u64>,
    pub names: Vec<u64>,
    pub nodes: Vec<Node>,
    pub recursive: bool,
    pub roots: Vec<u64>,
    pub sort: u64,
    pub sort: u64,
    pub tag: u8,
    pub trusted: bool,
    pub xs: Vec<u64>,
    Record(Vec<u64>, Tele, Tele),
    short(b, pos, tag, n)
    skip_uint(b, pos);
    sum + x * scale
    Tele { names, roots }
    text(b, pos);
    told.names[place]
    told_name(known, b, pos, told);
    true
    uints(b, pos, out, 2 * pairs)
    uints(b, pos, Vec::new(), n)
    want((place as usize) < told.levels.len(), NO_FRAME);
    want(*pos < b.len(), NO_FRAME);
    want(kind == 1, NO_FRAME);
    want(n <= b.len() as u64, NO_FRAME);
    want(place < told.names.len(), NO_FRAME);
    while byte(b, pos) >= 128 {}
    while i < x.len() {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while n > 0 {
    while x >= 128 {
    x
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if is(&name, &[99, 104, 97, 114]) {
    } else if is(name, &[49]) {
    } else {
    } else {
    };
#[expect(unused_variables)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! From the bytes of a frame to its parts (wire.md). Nothing is looked up, and the only refusal is that they are no frame.
/// A node with up to three numbers.
/// An external field has its type for `sort`.
/// Different texts have different labels, and "0" and "1" have 0 and 1.
/// How many names there are.
/// Label, child, label, child…
/// place among those told, and a child its distance back.
/// The operands in their order, but for the name of a binder; a list of them, or four, are `xs`. A name is its label, a level its
/// The part that begins at `pos`, which is moved past it.
/// What a door has been told: the label of each name, and each level as constant, parameter, offset, parameter, offset…
fn all_cons(known: &Names, b: &[u8], pos: &mut usize) -> Vec<Con> {
fn all_fields(known: &Names, b: &[u8], pos: &mut usize) -> Vec<Field> {
fn all_nodes(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> Vec<Node> {
fn bare(id: u64, body: Body) -> Part {
fn binder(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told, tag: u8, n: u8) -> Node {
fn byte(b: &[u8], pos: &mut usize) -> u8 {
fn con(known: &Names, b: &[u8], pos: &mut usize) -> Con {
fn definition(b: &[u8], pos: &mut usize) -> Body {
fn extension(b: &[u8], pos: &mut usize) -> u64 {
fn field(known: &Names, b: &[u8], pos: &mut usize) -> Field {
fn is(x: &[u8], y: &[u8]) -> bool {
fn item(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told, trusted: bool, tag: u8) -> Part {
fn judgment(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> Part {
fn label(known: &Names, name: &[u8]) -> u64 {
fn labeled(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> Vec<u64> {
fn level(b: &[u8], pos: &mut usize) -> Vec<u64> {
fn list(b: &[u8], pos: &mut usize) -> Vec<u64> {
fn one_node(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> Node {
fn payload(b: &[u8], pos: &mut usize) -> Vec<u64> {
fn reference(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told, tag: u8, n: u8) -> Node {
fn short(b: &[u8], pos: &mut usize, tag: u8, n: u8) -> Node {
fn skip_uint(b: &[u8], pos: &mut usize) {
fn tele(known: &Names, b: &[u8], pos: &mut usize) -> Tele {
fn teles(known: &Names, b: &[u8], pos: &mut usize) -> Vec<Tele> {
fn text(b: &[u8], pos: &mut usize) -> Vec<u8> {
fn texts(b: &[u8], pos: &mut usize) -> u64 {
fn told_level(b: &[u8], pos: &mut usize, told: &mut Told) -> u64 {
fn told_levels(b: &[u8], pos: &mut usize, told: &mut Told, mut n: u64) -> Vec<u64> {
fn told_name(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> u64 {
fn uints(b: &[u8], pos: &mut usize, mut out: Vec<u64>, mut n: u64) -> Vec<u64> {
pub enum Body {
pub fn part(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> Part {
pub fn uint(b: &[u8], pos: &mut usize) -> u64 {
pub struct Con {
pub struct Field {
pub struct Node {
pub struct Part {
pub struct Tele {
pub struct Told {
use crate::advice::door::Names;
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
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
