// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the bytes of a frame to its parts (wire.md). Nothing is looked up, and the only refusal is that they are no frame.
use crate::advice::door::Names;
use crate::prelude::*;

/// What a door has been told: the label of each name, and each level as constant, parameter, offset, parameter, offset…
pub struct Told {
    pub names: Vec<u64>,
    pub levels: Vec<Vec<u64>>,
}

/// The operands in their order, but for the name of a binder; a list of them, or four, are `xs`. A name is its label, a level its
/// place among those told, and a child its distance back.
pub struct Node {
    pub tag: u8,
    pub a: u64,
    pub b: u64,
    pub c: u64,
    pub xs: Vec<u64>,
}

pub struct Tele {
    pub names: Vec<u64>,
    pub roots: Vec<u64>,
}

/// An external field has its type for `sort`.
pub struct Field {
    pub recursive: bool,
    pub domains: Vec<u64>,
    pub sort: u64,
    pub indices: Vec<u64>,
}

pub struct Con {
    pub fields: Vec<Field>,
    pub sort: u64,
    pub indices: Vec<u64>,
    pub dims: u64,
    pub boundary: Vec<u64>,
}

pub enum Body {
    /// name
    BuiltIn(Vec<u8>),
    /// where the rank stands, kind, type, body or 0
    Def(usize, u8, u64, u64),
    /// universe, parameters, sorts, constructors
    Data(Vec<u64>, Tele, Vec<Tele>, Vec<Con>),
    /// universe, parameters, fields
    Record(Vec<u64>, Tele, Tele),
    Gift(u64),
    /// what to unfold first, kind, terms
    Judge(Vec<u64>, u8, Vec<u64>),
    /// extension
    BindSort(u64),
    /// extension, operation
    BindOp(u64, u64),
    NoGift,
}

pub struct Part {
    pub trusted: bool,
    pub id: u64,
    pub nodes: Vec<Node>,
    /// how many level parameters
    pub arity: u64,
    pub body: Body,
}

#[inline(always)]
fn byte(b: &[u8], pos: &mut usize) -> u8 {
    want(*pos < b.len(), NO_FRAME);
    let x = b[*pos];
    *pos += 1;
    x
}

#[inline(always)]
pub fn uint(b: &[u8], pos: &mut usize) -> u64 {
    let mut x = byte(b, pos) as u64;
    let (mut sum, mut scale) = (0u64, 1u64);
    while x >= 128 {
        sum += (x - 128) * scale;
        scale *= 128;
        x = byte(b, pos) as u64;
    }
    sum + x * scale
}

fn skip_uint(b: &[u8], pos: &mut usize) {
    while byte(b, pos) >= 128 {}
}

fn uints(b: &[u8], pos: &mut usize, mut out: Vec<u64>, mut n: u64) -> Vec<u64> {
    while n > 0 {
        out.push(uint(b, pos));
        n -= 1;
    }
    out
}

fn list(b: &[u8], pos: &mut usize) -> Vec<u64> {
    let n = uint(b, pos);
    uints(b, pos, Vec::new(), n)
}

fn text(b: &[u8], pos: &mut usize) -> Vec<u8> {
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    while n > 0 {
        out.push(byte(b, pos));
        n -= 1;
    }
    out
}

fn payload(b: &[u8], pos: &mut usize) -> Vec<u64> {
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    while n > 0 {
        out.push(byte(b, pos) as u64);
        n -= 1;
    }
    out
}

/// How many names there are.
fn texts(b: &[u8], pos: &mut usize) -> u64 {
    let count = uint(b, pos);
    let mut n = count;
    while n > 0 {
        text(b, pos);
        n -= 1;
    }
    count
}

fn is(x: &[u8], y: &[u8]) -> bool {
    if x.len() != y.len() {
        return false;
    }
    let mut i = 0;
    while i < x.len() {
        if x[i] != y[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Different texts have different labels, and "0" and "1" have 0 and 1.
fn label(known: &Names, name: &[u8]) -> u64 {
    if is(name, &[48]) {
        0
    } else if is(name, &[49]) {
        1
    } else {
        let n = advice::door::number(known, name);
        assert!(is(name, &advice::door::spelling(known, n)));
        n + 2
    }
}

fn extension(b: &[u8], pos: &mut usize) -> u64 {
    let name = text(b, pos);
    if is(&name, &[110, 97, 116]) {
        0
    } else if is(&name, &[99, 104, 97, 114]) {
        1
    } else {
        want(is(&name, &[115, 116, 114, 105, 110, 103]), NO_FRAME);
        2
    }
}

#[inline(always)]
fn told_name(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> u64 {
    let place = uint(b, pos) as usize;
    if place == told.names.len() {
        told.names.push(label(known, &text(b, pos)));
    }
    want(place < told.names.len(), NO_FRAME);
    told.names[place]
}

fn level(b: &[u8], pos: &mut usize) -> Vec<u64> {
    let mut out = Vec::new();
    out.push(uint(b, pos));
    let pairs = uint(b, pos);
    uints(b, pos, out, 2 * pairs)
}

fn told_level(b: &[u8], pos: &mut usize, told: &mut Told) -> u64 {
    let place = uint(b, pos);
    if place as usize == told.levels.len() {
        told.levels.push(level(b, pos));
    }
    want((place as usize) < told.levels.len(), NO_FRAME);
    place
}

fn told_levels(b: &[u8], pos: &mut usize, told: &mut Told, mut n: u64) -> Vec<u64> {
    let mut out = Vec::new();
    while n > 0 {
        out.push(told_level(b, pos, told));
        n -= 1;
    }
    out
}

/// Label, child, label, child…
fn labeled(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told) -> Vec<u64> {
    let (mut n, mut out) = (uint(b, pos), Vec::new());
    while n > 0 {
        out.push(told_name(known, b, pos, told));
        out.push(uint(b, pos));
        n -= 1;
    }
    out
}

/// A node with up to three numbers.
#[inline(always)]
fn short(b: &[u8], pos: &mut usize, tag: u8, n: u8) -> Node {
    let x = if n > 0 { uint(b, pos) } else { 0 };
    let y = if n > 1 { uint(b, pos) } else { 0 };
    let z = if n > 2 { uint(b, pos) } else { 0 };
    Node {
        tag,
        a: x,
        b: y,
        c: z,
        xs: Vec::new(),
    }
}

#[inline(always)]
fn binder(known: &Names, b: &[u8], pos: &mut usize, told: &mut Told, tag: u8, n: u8) -> Node {
    told_name(known, b, pos, told);
