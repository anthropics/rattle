

























































                &mut h.arena,
                aux,
                flags,
                flags,
                flags,
                flags: flags | raw::flags(kids[0]) & BUT_OPEN,
                hint::celled(&h.spare, tag),
                kids,
                tag,
                top: 0,
                top: aux + 1,
                top: raw::top(kids[0]),
                weight: 0,
                weight: 0,
                weight: 0,
            );
            0,
            0,
            1,
            add_listed(set, k, b, count);
            bound: 0,
            far: Vec::new(),
            flags: s.flags | raw::flags(k),
            let t = build(
            many: false,
            mask: 0,
            raw::set_link(&mut h.arena, young, t);
            return 0;
            return false;
            return first;
            return n;
            return none();
            return shared;
            return t;
            return t;
            return true;
            set.many = true;
            set.mask |= 0x8000_0000_0000_0000;
            Sums {
            Sums {
            Sums {
            top: larger(s.top, raw::top(k)),
            v.push(i);
            weight: s.weight.wrapping_add(raw::weight(k) as u64),
            },
            },
            },
        &list(set),
        &mut h.arena,
        (
        (
        (
        )
        )
        )
        1 => sized::<1>(h, flags, tag, aux, kids),
        2 => sized::<2>(h, flags, tag, aux, kids),
        3 => sized::<3>(h, flags, tag, aux, kids),
        4 => sized::<4>(h, flags, tag, aux, kids),
        5 => sized::<5>(h, flags, tag, aux, kids),
        6 => sized::<6>(h, flags, tag, aux, kids),
        7 => sized::<7>(h, flags, tag, aux, kids),
        8 => sized::<8>(h, flags, tag, aux, kids),
        96 | 98 => 1,
        99 => 2,
        _ => 0,
        _ => sized::<0>(h, flags, tag, aux, kids),
        a,
        a,
        a: none(),
        add_index(set, listed_at(k, j), b);
        add_kid(&mut set, kids[i], binds(tag, i));
        assert!(aux < 0xffff_ffff);
        assert!(kids.len() == 0);
        aux(t) as usize
        aux(t) as usize + 1
        aux,
        aux,
        b,
        bits >>= 1;
        bound,
        build_open(a, cells, s.flags, tag, aux, s.top, weight, kids, first)
        by_link(h, flags, tag, aux, kids)
        by_pool(h, flags, tag, aux, kids)
        c,
        cx,
        cx: none(),
        e.v
        empty(&mut t.table);
        first,
        flags,
        flags,
        hint::add(&mut t.index, key, t.rows.len());
        hint::celled(&h.spare, tag),
        hint::clear(&mut t.index);
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        i += 1;
        if !raw::same(raw::kid(t, i), kids[i]) {
        if bits & 1 != 0 {
        if count == 0 {
        if is(first, tag, aux, kids) {
        if is(t, tag, aux, kids) {
        if keyed(&t.rows[n - 1], kind, cx, a, b, c) {
        if n == 0 {
        if n == 0 {
        if raw::tag(first) == NONE {
        if raw::tag(shared) != NONE {
        if v[i] == x {
        Indices {
        intern(h, flags, tag, aux, kids)
        j += 1;
        kids,
        kids,
        kids,
        kind,
        let count = listed(k);
        let first = raw::link(&h.arena, young);
        let k = kids[i];
        let n = hint::find(&t.index, key, skip);
        let n = hint::find(index, key, skip);
        let shared = in_pool(&mut h.pool, none(), tag, aux, kids);
        let t = nodes[n - 1];
        marks & 7
        marks & 7 | PARAMS
        mask,
        none()
        put_row(&mut t.spilt, kind, cx, a, none(), none(), v)
        raw::cell(&t.cells, kind, cx, a)
        raw::closed_node(a, tag, s.flags, aux, s.top, weight, kids, cells)
        raw::leaf(tag, flags, aux)
        raw::listed_at(t, k)
        raw::loose(t)
        raw::set_cell(&mut t.cells, kind, cx, a, v)
        return get_near(t, cx, a);
        return known;
        return known;
        return none();
        return put_near(t, cx, a, v);
        return raw::closed_node(a, tag, flags & BUT_OPEN, aux, top, weight, kids, cells);
        return raw::leaf(tag, OPEN, aux);
        return raw::mask(t);
        return Vec::new();
        s = Sums {
        set.far.push(x - b);
        set.many = true;
        set.mask |= 0x8000_0000_0000_0000;
        skip += 1;
        skip += 1;
        spilt(t, kind, cx, a)
        t.live = true;
        t.near = blank();
        t.rows = Vec::with_capacity(512);
        t.rows.push(e);
        t.rows[n - 1] = e;
        tag,
        tag,
        tag,
        top,
        v,
        v: none(),
        weight,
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
        },
        };
    )
    );
    );
    /// All its nodes go into the pool.
    /// Cells for which the node has no room.
    /// It looks in the pool before it makes a node that has no kid of its own.
    /// Rows of the kind `BRIEF`, one to a place. They count only while `live`.
    /// The first node made over a youngest kid is that kid's link. The others are here.
    [Near {
    a: &mut raw::Arena,
    a: T,
    a: T,
    arena: raw::Arena,
    assert!(N == 0 || kids.len() == N);
    assert!(raw::tag(first) != NONE);
    assert!(v.len() == 0);
    aux: u64,
    b: T,
    bound: usize,
    by_index(h, age, flags, tag, aux, kids)
    c: T,
    cells: bool,
    cells: raw::Cells,
    cx: T,
    cx: T,
    draft: bool,
    e.kind == kind && same(e.cx, cx) && same(e.a, a) && same(e.b, b) && same(e.c, c)
    empty(&mut t.spilt);
    empty(&mut t.table);
    false
    far: Vec<usize>,
    first
    first: usize,
    flags: u8,
    flags: u8,
    get_row(&t.spilt, kind, cx, a, none(), none())
    get_row(&t.table, kind, cx, a, b, c)
    h.nodes.push(t);
    hint::add(&mut h.index, key, h.nodes.len());
    hint::give(&mut h.spare, v)
    if !t.live {
    if !t.live {
    if a < b { b } else { a }
    if age != 0 {
    if all.len() > 64 { Vec::new() } else { all }
    if fits(tag, aux, kids.len()) {
    if h.draft && age == 0 {
    if h.pooled {
    if i < 64 { 1 << i } else { 0 }
    if is(t, tag, aux, kids) { t } else { none() }
    if is_brief(kind, b, c) {
    if is_brief(kind, b, c) {
    if n == 0 {
    if n == 0 { none() } else { t.rows[n - 1].v }
    if n > 64 {
    if n > bound { n - b } else { bound }
    if raw::serves(&t.cells, cx, a) {
    if raw::serves(&t.cells, cx, a) {
    if raw::tag(known) != NONE {
    if raw::tag(known) != NONE {
    if s.flags & OPEN == 0 {
    if same(e.a, a) && same(e.cx, cx) {
    if set.bound == 0 {
    if set.many || set.bound <= 64 {
    if t.rows.len() != 0 {
    if t.table.rows.len() >= 0x100_0000 {
    if tag == BVAR {
    if tag == CLO || tag == WCLO {
    if tag == PARAM {
    if tag >= BINDERS && i >= first { 1 } else { 0 }
    if tag(t) != BVAR {
    if tag(t) == BVAR {
    if tag(t) == BVAR {
    if tag(t) == BVAR { 1 } else { raw::listed(t) }
    if x < 64 {
    index: hint::Index,
    index: hint::Index,
    kids == 0 && aux < 0x1_0000_0000_0000 && tag != FVAR
    kids: &[T],
    kind == BRIEF && same(b, none()) && same(c, none())
    kind: u8,
    let (first, s) = start(flags, tag, aux, kids);
    let (mask, bound) = (set.mask, set.bound);
    let age = raw::age(&h.arena, young);
    let all = with_bits(set.far, set.mask);
    let e = Entry {
    let e = t.near[hint::near_key(cx, a) % NEAR];
    let first = in_pool(&mut h.pool, t, tag, aux, kids);
    let first = match tag {
    let flags = own_flags(marks, tag);
    let i = aux(t);
    let key = hint::node_key(age, tag, aux, kids);
    let key = hint::row_key(kind, cx, a, b, c);
    let known = find_node(&h.index, &h.nodes, key, tag, aux, kids);
    let known = in_pool(&mut h.pool, none(), tag, aux, kids);
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut j = 0;
    let mut skip = 0;
    let mut skip = 0;
    let n = find_row(t, hint::row_key(kind, cx, a, b, c), kind, cx, a, b, c);
    let n = find_row(t, key, kind, cx, a, b, c);
    let n = loose(k);
    let s = sum(s, kids, first);
    let set = gather(
    let t = build(
    let t = build(&mut h.arena, false, flags, tag, aux, kids);
    let t = pool::share(p, new, tag, aux, kids);
    let v = hint::take(&mut h.spare);
    let weight = hint::weight(tag, s.weight);
    let young = hint::youngest(&h.arena, kids);
    live: bool,
    loop {
    loop {
    many: bool,
    mask: u64,
    match kids.len() {
    mk_marked(h, 0, tag, aux, kids)
    near: [Near; NEAR],
    nodes: Vec<T>,
    pool: pool::Pool,
    pooled: bool,
    put_row(&mut t.table, kind, cx, a, b, c, v)
    raw::aux(t)
    raw::flags(t) & 7
    raw::flags(t) & OPEN == 0
    raw::flags(t) & PARAMS != 0
    raw::forget(&mut t.cells);
    raw::kid(t, i)
    raw::lasting(t)
    raw::leaf(NONE, 0, 0)
    raw::len(t)
    raw::open_node(
    raw::same(a, b)
    raw::tag(t)
    raw::tag(t) == tag && raw::aux(t) == aux && raw::len(t) == kids.len() && has_kids(t, kids)
    raw::top(t)
    raw::weight(t)
    raw::word(t)
    rows: Vec<Entry>,
    s
    set
    set.bound = raise(set.bound, n, b);
    set.mask |= mask(k) >> b;
    spare: hint::Spare,
    spilt: Rows,
    t
    t.live = false;
    t.near[hint::near_key(cx, a) % NEAR] = Near { cx, a, v };
    table: Rows,
    tag: u8,
    top: u64,
    top: u64,
    true
    v
    v
    v: T,
    v: T,
    weight: u64,
    weight: u8,
    while bits != 0 {
    while i < kids.len() {
    while i < kids.len() {
    while i < kids.len() {
    while i < v.len() {
    while j < count {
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
    } else if !holds(&set.far, x - b) {
    } else if set.far.len() > 64 {
    } else if tag == FVAR {
    } else if x - b < 64 {
    } else {
    } else {
    } else {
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
    }; NEAR]
#![allow(clippy::len_zero, clippy::ptr_arg)]
#![deny(unsafe_code)]
#[allow(unsafe_code)]
#[allow(unsafe_code)]
#[derive(Clone, Copy)]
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
) -> T {
// Clippy's advice here is a slice or a method of std. The proof is written over the vectors and the plain operations.
// Copyright 2026 Anthropic PBC
// Flags, above the three marks.
// Hints: the proof assumes nothing of these.
// SPDX-License-Identifier: Apache-2.0
//! Immutable trees with one word for equal parts, and memo tables. To the kernel a `T` is a tree: tag, aux, kids.
//! This file is proved against raw.rs and pool.rs.
/// [text, …]: the loose variables of kid 0 are not the node's
/// `none()`, or something that was put under this key.
/// A copy of the code for each small number of kids, so that it has no loops.
/// A row of this kind, with b and c `none()`, is found sooner and may be lost at any time.
/// A set of indices: all are below `bound`, those below 64 are in `mask`, and the others are in `far` unless `many`.
/// Adds the loose indices of a kid that stands under b ≤ 1 binders.
/// An empty vector from a pool, and its way back.
/// At 2²⁴ rows all are forgotten.
/// aux: a level parameter's number
/// aux: a number
/// aux: de Bruijn index
/// aux: name; [type]
/// Bit i is set if index i < 64 is loose.
/// Empties the tables and the cells. Every task begins with it.
/// Every loose index is below this.
/// Every name of an `FVAR` anywhere in the tree is below this.
/// False only if no `PARAM` is anywhere in the tree.
/// For a tree with `loose` above 64: how many loose indices it lists, which are then all there are; 0 if they are too many (over 64).
/// From this tag on, a node binds one variable in its kids: 96 and 98 from kid 1 on, 99 from kid 2 on, the others in all. Tags are below 128.
/// If two threads make a node at once, both get the one that was added first.
/// In no order.
/// It lies in a lasting heap. A leaf with aux below 2⁴⁸ lies in its word, and in no heap.
/// No bound variable is loose.
/// No tree: what a table gives when it has nothing.
/// One more than the row's place, or 0.
/// Panics past the end.
/// Size as a tree, saturating; a closure or free variable counts 1.
/// The first kid whose loose variables are the node's, and the sums before it.
/// The marks of the node and all that lies below it, ORed.
/// The same at kind 0 or 1, with b and c `none()`. It lies in the node where it can, and is not forgotten.
/// The same with marks of its own (the low 3 bits).
/// The whole set, or nothing.
/// True only of equal trees; always true of equal trees that one heap made with the same marks.
/// What a node gets from its kids.
const BUT_OPEN: u8 = 23;
const NEAR: usize = 512;
const OPEN: u8 = 8;
const PARAMS: u8 = 16;
fn add_index(set: &mut Indices, x: usize, b: usize) {
fn add_kid(set: &mut Indices, k: T, b: usize) {
fn add_listed(set: &mut Indices, k: T, b: usize, count: usize) {
fn binds(tag: u8, i: usize) -> usize {
fn blank() -> [Near; NEAR] {
fn build(a: &mut raw::Arena, cells: bool, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
fn build_open(
fn by_index(h: &mut Heap, age: usize, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
fn by_link(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
fn by_pool(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
fn empty(t: &mut Rows) {
fn find_node(index: &hint::Index, nodes: &Vec<T>, key: u64, tag: u8, aux: u64, kids: &[T]) -> T {
fn find_row(t: &Rows, key: u64, kind: u8, cx: T, a: T, b: T, c: T) -> usize {
fn fits(tag: u8, aux: u64, kids: usize) -> bool {
fn gather(mut set: Indices, tag: u8, kids: &[T], mut i: usize) -> Indices {
fn get_near(t: &Memo, cx: T, a: T) -> T {
fn get_row(t: &Rows, kind: u8, cx: T, a: T, b: T, c: T) -> T {
fn has_kids(t: T, kids: &[T]) -> bool {
fn holds(v: &Vec<usize>, x: usize) -> bool {
fn in_pool(p: &mut pool::Pool, new: T, tag: u8, aux: u64, kids: &[T]) -> T {
fn intern(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
fn is(t: T, tag: u8, aux: u64, kids: &[T]) -> bool {
fn is_brief(kind: u8, b: T, c: T) -> bool {
fn keyed(e: &Entry, kind: u8, cx: T, a: T, b: T, c: T) -> bool {
fn larger(a: u64, b: u64) -> u64 {
fn list(set: Indices) -> Vec<usize> {
fn own_flags(marks: u8, tag: u8) -> u8 {
fn put_near(t: &mut Memo, cx: T, a: T, v: T) {
fn put_row(t: &mut Rows, kind: u8, cx: T, a: T, b: T, c: T, v: T) {
fn raise(bound: usize, n: usize, b: usize) -> usize {
fn sized<const N: usize>(h: &mut Heap, flags: u8, tag: u8, aux: u64, kids: &[T]) -> T {
fn spilt(t: &Memo, kind: u8, cx: T, a: T) -> T {
fn start(flags: u8, tag: u8, aux: u64, kids: &[T]) -> (usize, Sums) {
fn sum(mut s: Sums, kids: &[T], mut i: usize) -> Sums {
fn with_bits(mut v: Vec<usize>, mut bits: u64) -> Vec<usize> {
mod hint;
mod life;
mod pool;
mod raw;
pub const BINDERS: u8 = 96;
pub const BRIEF: u8 = 2;
pub const BVAR: u8 = 1;
pub const CLO: u8 = 5;
pub const FVAR: u8 = 2;
pub const NAT: u8 = 4;
pub const NONE: u8 = 0;
pub const PARAM: u8 = 3;
pub const WCLO: u8 = 6;
pub fn aux(t: T) -> u64 {
pub fn cell(t: &Memo, kind: u8, cx: T, a: T) -> T {
pub fn closed(t: T) -> bool {
pub fn forget(t: &mut Memo) {
pub fn get(t: &Memo, kind: u8, cx: T, a: T, b: T, c: T) -> T {
pub fn give(h: &mut Heap, v: Vec<T>) {
pub fn has_params(t: T) -> bool {
pub fn kid(t: T, i: usize) -> T {
pub fn lasting(t: T) -> bool {
pub fn len(t: T) -> usize {
pub fn listed(t: T) -> usize {
pub fn listed_at(t: T, k: usize) -> usize {
pub fn loose(t: T) -> usize {
pub fn marks(t: T) -> u8 {
pub fn mask(t: T) -> u64 {
pub fn mk(h: &mut Heap, tag: u8, aux: u64, kids: &[T]) -> T {
pub fn mk_marked(h: &mut Heap, marks: u8, tag: u8, aux: u64, kids: &[T]) -> T {
pub fn none() -> T {
pub fn put(t: &mut Memo, kind: u8, cx: T, a: T, b: T, c: T, v: T) {
pub fn same(a: T, b: T) -> bool {
pub fn set_cell(t: &mut Memo, kind: u8, cx: T, a: T, v: T) {
pub fn tag(t: T) -> u8 {
pub fn take(h: &mut Heap) -> Vec<T> {
pub fn top(t: T) -> u64 {
pub fn weight(t: T) -> u8 {
pub fn word(t: T) -> u64 {
pub struct Heap {
pub struct Memo {
pub use hint::{NoRoom, no_room, want_room};
pub use life::{is_made, join, make_room, new, owns, reset, successor, used};
pub use pool::Pool;
pub use raw::{Full, T};
struct Entry {
struct Indices {
struct Near {
struct Rows {
struct Sums {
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
