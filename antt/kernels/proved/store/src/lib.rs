// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Immutable trees with one word for equal parts, and memo tables. To the kernel a `T` is a tree: tag, aux, kids.
//! This file is proved against raw.rs and pool.rs.
#![deny(unsafe_code)]
// Clippy's advice here is a slice or a method of std. The proof is written over the vectors and the plain operations.
#![allow(clippy::len_zero, clippy::ptr_arg)]

mod hint;
#[allow(unsafe_code)]
mod life;
mod pool;
#[allow(unsafe_code)]
mod raw;

pub use hint::{NoRoom, no_room, want_room};
pub use life::{is_made, join, make_room, new, owns, reset, successor, used};
pub use pool::Pool;
pub use raw::{Full, T};

/// No tree: what a table gives when it has nothing.
pub const NONE: u8 = 0;
/// aux: de Bruijn index
pub const BVAR: u8 = 1;
/// aux: name; [type]
pub const FVAR: u8 = 2;
/// aux: a level parameter's number
pub const PARAM: u8 = 3;
/// aux: a number
pub const NAT: u8 = 4;
/// [text, …]: the loose variables of kid 0 are not the node's
pub const CLO: u8 = 5;
pub const WCLO: u8 = 6;
/// From this tag on, a node binds one variable in its kids: 96 and 98 from kid 1 on, 99 from kid 2 on, the others in all. Tags are below 128.
pub const BINDERS: u8 = 96;

// Flags, above the three marks.
const OPEN: u8 = 8;
const PARAMS: u8 = 16;
const BUT_OPEN: u8 = 23;

pub struct Heap {
    arena: raw::Arena,
    /// The first node made over a youngest kid is that kid's link. The others are here.
    nodes: Vec<T>,
    index: hint::Index,
    spare: hint::Spare,
    pool: pool::Pool,
    /// It looks in the pool before it makes a node that has no kid of its own.
    draft: bool,
    /// All its nodes go into the pool.
    pooled: bool,
}

#[inline(always)]
pub fn none() -> T {
    raw::leaf(NONE, 0, 0)
}
#[inline(always)]
pub fn tag(t: T) -> u8 {
    raw::tag(t)
}
#[inline(always)]
pub fn aux(t: T) -> u64 {
    raw::aux(t)
}
#[inline(always)]
pub fn len(t: T) -> usize {
    raw::len(t)
}
/// Panics past the end.
#[inline(always)]
pub fn kid(t: T, i: usize) -> T {
    raw::kid(t, i)
}
/// True only of equal trees; always true of equal trees that one heap made with the same marks.
#[inline(always)]
pub fn same(a: T, b: T) -> bool {
    raw::same(a, b)
}
/// No bound variable is loose.
#[inline(always)]
pub fn closed(t: T) -> bool {
    raw::flags(t) & OPEN == 0
}
/// Every loose index is below this.
#[inline(always)]
pub fn loose(t: T) -> usize {
    if tag(t) == BVAR {
        aux(t) as usize + 1
    } else {
        raw::loose(t)
    }
}
/// Bit i is set if index i < 64 is loose.
#[inline(always)]
pub fn mask(t: T) -> u64 {
    if tag(t) != BVAR {
        return raw::mask(t);
    }
    let i = aux(t);
    if i < 64 { 1 << i } else { 0 }
}
/// For a tree with `loose` above 64: how many loose indices it lists, which are then all there are; 0 if they are too many (over 64).
#[inline(always)]
pub fn listed(t: T) -> usize {
    if tag(t) == BVAR { 1 } else { raw::listed(t) }
}
/// In no order.
#[inline(always)]
pub fn listed_at(t: T, k: usize) -> usize {
    if tag(t) == BVAR {
        aux(t) as usize
    } else {
        raw::listed_at(t, k)
    }
}
/// Every name of an `FVAR` anywhere in the tree is below this.
#[inline(always)]
pub fn top(t: T) -> u64 {
    raw::top(t)
}
/// False only if no `PARAM` is anywhere in the tree.
#[inline(always)]
pub fn has_params(t: T) -> bool {
    raw::flags(t) & PARAMS != 0
}

// Hints: the proof assumes nothing of these.
/// The marks of the node and all that lies below it, ORed.
#[inline(always)]
pub fn marks(t: T) -> u8 {
    raw::flags(t) & 7
}
/// It lies in a lasting heap. A leaf with aux below 2⁴⁸ lies in its word, and in no heap.
#[inline(always)]
pub fn lasting(t: T) -> bool {
    raw::lasting(t)
}
/// Size as a tree, saturating; a closure or free variable counts 1.
#[inline(always)]
pub fn weight(t: T) -> u8 {
    raw::weight(t)
}
#[inline(always)]
pub fn word(t: T) -> u64 {
    raw::word(t)
}

#[inline(always)]
pub fn mk(h: &mut Heap, tag: u8, aux: u64, kids: &[T]) -> T {
    mk_marked(h, 0, tag, aux, kids)
}

/// The same with marks of its own (the low 3 bits).
#[inline(always)]
pub fn mk_marked(h: &mut Heap, marks: u8, tag: u8, aux: u64, kids: &[T]) -> T {
    if tag == BVAR {
        assert!(kids.len() == 0);
        assert!(aux < 0xffff_ffff);
        return raw::leaf(tag, OPEN, aux);
    }
    let flags = own_flags(marks, tag);
    if fits(tag, aux, kids.len()) {
        raw::leaf(tag, flags, aux)
    } else {
        intern(h, flags, tag, aux, kids)
    }
}

#[inline(always)]
fn own_flags(marks: u8, tag: u8) -> u8 {
    if tag == PARAM {
        marks & 7 | PARAMS
    } else {
        marks & 7
    }
}

#[inline(always)]
fn fits(tag: u8, aux: u64, kids: usize) -> bool {
    kids == 0 && aux < 0x1_0000_0000_0000 && tag != FVAR
}

/// A copy of the code for each small number of kids, so that it has no loops.
#[inline(always)]
fn intern(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
    match kids.len() {
        1 => sized::<1>(h, flags, tag, aux, kids),
        2 => sized::<2>(h, flags, tag, aux, kids),
        3 => sized::<3>(h, flags, tag, aux, kids),
        4 => sized::<4>(h, flags, tag, aux, kids),
        5 => sized::<5>(h, flags, tag, aux, kids),
        6 => sized::<6>(h, flags, tag, aux, kids),
        7 => sized::<7>(h, flags, tag, aux, kids),
        8 => sized::<8>(h, flags, tag, aux, kids),
        _ => sized::<0>(h, flags, tag, aux, kids),
    }
}

#[inline(never)]
fn sized<const N: usize>(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
    assert!(N == 0 || kids.len() == N);
    if h.pooled {
        by_pool(h, flags, tag, aux, kids)
    } else {
        by_link(h, flags, tag, aux, kids)
    }
}

#[inline(always)]
fn by_link(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
    let young = hint::youngest(&h.arena, kids);
    let age = raw::age(&h.arena, young);
    if age != 0 {
        let first = raw::link(&h.arena, young);
        if raw::tag(first) == NONE {
            let t = build(
                &mut h.arena,
                hint::celled(&h.spare, tag),
                flags,
                tag,
                aux,
                kids,
            );
            raw::set_link(&mut h.arena, young, t);
            return t;
        }
        if is(first, tag, aux, kids) {
            return first;
        }
    }
    by_index(h, age, flags, tag, aux, kids)
}

#[inline(always)]
fn by_index(h: &mut Heap, age: usize, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
    let key = hint::node_key(age, tag, aux, kids);
    let known = find_node(&h.index, &h.nodes, key, tag, aux, kids);
    if raw::tag(known) != NONE {
        return known;
    }
    if h.draft && age == 0 {
        let shared = in_pool(&mut h.pool, none(), tag, aux, kids);
        if raw::tag(shared) != NONE {
            return shared;
        }
    }
    let t = build(
        &mut h.arena,
        hint::celled(&h.spare, tag),
        flags,
        tag,
        aux,
        kids,
    );
    h.nodes.push(t);
    hint::add(&mut h.index, key, h.nodes.len());
    t
}

/// If two threads make a node at once, both get the one that was added first.
#[inline(never)]
fn by_pool(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
    let known = in_pool(&mut h.pool, none(), tag, aux, kids);
    if raw::tag(known) != NONE {
        return known;
    }
    let t = build(&mut h.arena, false, flags, tag, aux, kids);
    let first = in_pool(&mut h.pool, t, tag, aux, kids);
    assert!(raw::tag(first) != NONE);
    first
}

#[inline(never)]
fn in_pool(p: &mut pool::Pool, new: T, tag: u8, aux: u64, kids: &[T]) -> T {
    let t = pool::share(p, new, tag, aux, kids);
    if is(t, tag, aux, kids) { t } else { none() }
}

#[inline(always)]
fn find_node(index: &hint::Index, nodes: &Vec<T>, key: u64, tag: u8, aux: u64, kids: &[T]) -> T {
    let mut skip = 0;
    loop {
        let n = hint::find(index, key, skip);
        if n == 0 {
            return none();
        }
        let t = nodes[n - 1];
        if is(t, tag, aux, kids) {
            return t;
        }
        skip += 1;
    }
}

#[inline(always)]
fn is(t: T, tag: u8, aux: u64, kids: &[T]) -> bool {
    raw::tag(t) == tag && raw::aux(t) == aux && raw::len(t) == kids.len() && has_kids(t, kids)
}

#[inline(always)]
fn has_kids(t: T, kids: &[T]) -> bool {
    let mut i = 0;
    while i < kids.len() {
        if !raw::same(raw::kid(t, i), kids[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// What a node gets from its kids.
struct Sums {
    flags: u8,
    top: u64,
    weight: u64,
}

#[inline(always)]
fn larger(a: u64, b: u64) -> u64 {
    if a < b { b } else { a }
}

#[inline(always)]
fn sum(mut s: Sums, kids: &[T], mut i: usize) -> Sums {
    while i < kids.len() {
        let k = kids[i];
        s = Sums {
            flags: s.flags | raw::flags(k),
            top: larger(s.top, raw::top(k)),
            weight: s.weight.wrapping_add(raw::weight(k) as u64),
        };
        i += 1;
    }
    s
}

/// The first kid whose loose variables are the node's, and the sums before it.
#[inline(always)]
fn start(flags: u8, tag: u8, aux: u64, kids: &[T]) -> (usize, Sums) {
    if tag == CLO || tag == WCLO {
        (
            1,
            Sums {
                flags: flags | raw::flags(kids[0]) & BUT_OPEN,
                top: raw::top(kids[0]),
                weight: 0,
            },
        )
    } else if tag == FVAR {
        (
            0,
            Sums {
                flags,
                top: aux + 1,
                weight: 0,
            },
