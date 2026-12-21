// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small enough for Miri (miri.sh), which judges each access; those named `threads` run under many schedules.

use super::*;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;

fn arena(lasting: bool) -> (Arena, Cells) {
    // SAFETY: each test reads a node only while its arena stands and has not been reset.
    unsafe { reserve(lasting, 1 << 21) }
}

fn number(n: u64) -> T {
    leaf(4, 0, n)
}

/// What a node was made of: tag, flags, aux, top, weight, kids, mask, loose, list.
type Parts = (u8, u8, u64, u64, u8, Vec<u64>, u64, usize, Vec<usize>);

fn make(a: &mut Arena, parts: &Parts, cells: bool) -> T {
    let (tag, flags, aux, top, weight, kids, mask, loose, list) = parts.clone();
    let kids = Vec::from_iter(kids.into_iter().map(T));
    match flags & 8 {
        0 => closed_node(a, tag, flags, aux, top, weight, &kids, cells),
        _ => open_node(a, tag, flags, aux, top, weight, &kids, mask, loose, &list),
    }
}

fn parts(t: T) -> Parts {
    let kids = Vec::from_iter((0..len(t)).map(|k| word(kid(t, k))));
    let list = Vec::from_iter((0..listed(t)).map(|k| listed_at(t, k)));
    let (m, l) = (mask(t), loose(t));
    (
        tag(t),
        flags(t),
        aux(t),
        top(t),
        weight(t),
        kids,
        m,
        l,
        list,
    )
}

/// Each shape of node, at the edges of each field.
fn shapes(kids: &[T]) -> Vec<Parts> {
    let mut all = Vec::new();
    let kids = Vec::from_iter(kids.iter().map(|&k| word(k)));
    for (aux, top) in [(0, 0), (u64::MAX, 0), (0, 0xff_ffff)] {
        all.push((127, 23, aux, top, 255, kids.clone(), 0, 0, vec![]));
        for (mask, loose, list) in [
            (0xff_ffff, 24, vec![]),
            (1, 2, vec![]),
            (1 << 24, 25, vec![]),
            (u64::MAX, 0xffff_ffff, vec![0xffff_fffe]),
            (0, 70, vec![69, 64]),
            (1, 200, Vec::from_iter(137..200)),
        ] {
            all.push((1, 31, aux, top, 1, kids.clone(), mask, loose, list));
        }
    }
    all
}

#[test]
fn nodes_of_each_shape_read_back_beside_those_of_each_other() {
    for lasting in [true, false] {
        let (mut a, _) = arena(lasting);
        let all = [shapes(&[]), shapes(&[number(!0 >> 16), T(0)])].concat();
        let mut made = Vec::new();
        for (k, first) in all.iter().enumerate() {
            for second in [0, 1, 4, 7, 21].map(|step| &all[(k + step) % all.len()]) {
                let pair = [first, second].map(|it| make(&mut a, it, !lasting));
                set_link(&mut a, pair[0], pair[1]);
                made.push((pair, [first, second]));
            }
        }
        for ([x, y], [first, second]) in made {
            assert_eq!([&parts(x), &parts(y)], [first, second]);
            assert!(same(link(&a, x), y) && same(link(&a, y), T(0)));
            assert_eq!(self::lasting(x), lasting);
        }
    }
}

#[test]
fn an_arena_is_filled_to_its_last_word_and_no_further() {
    for (lasting, aux) in [(true, 0), (true, 1), (false, 0)] {
        // SAFETY: no node is read after the drop.
        let (mut a, _) = unsafe { reserve(lasting, 1 << 12) };
        let mut made = Vec::new();
        for kids in [100, 7, 1, 0] {
            let kids = vec![number(kids as u64); kids];
            let fill = || {
