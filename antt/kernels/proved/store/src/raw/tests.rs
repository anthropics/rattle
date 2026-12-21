













                        *last = t;
                        let (a, last) = &mut *shared.lock().expect("whole");
                        let t = make(a, shape, false);
                        set_link(a, *last, t);
                        t
                    assert!(same(link(&own, t), T(0)) && len(kid(t, 0)) < 2);
                    assert_eq!(&parts(t), shape);
                    let over = closed_node(&mut own, 9, 0, 0, 0, 1, &[t], true);
                    let shape = &shapes(&[shared.lock().expect("whole").1])[[0, 1, 4, 7][k % 4]];
                    let t = {
                    made.push(closed_node(&mut a, 9, 0, aux, 0, 1, &kids, false));
                    set_link(&mut own, t, over);
                    };
                for k in 0..6 {
                let (mut own, _) = arena(false);
                let pair = [first, second].map(|it| make(&mut a, it, !lasting));
                loop {
                made.push((pair, [first, second]));
                set_link(&mut a, pair[0], pair[1]);
                }
                }
            (0, 70, vec![69, 64]),
            (0xff_ffff, 24, vec![]),
            (1 << 24, 25, vec![]),
            (1, 2, vec![]),
            (1, 200, Vec::from_iter(137..200)),
            (u64::MAX, 0xffff_ffff, vec![0xffff_fffe]),
            all.push((1, 31, aux, top, 1, kids.clone(), mask, loose, list));
            assert!((0..len(t)).all(|k| self::aux(kid(t, k)) == len(t) as u64));
            assert!(end.is_err_and(|it| it.is::<Full>()));
            assert!(same(link(&a, x), y) && same(link(&a, y), T(0)));
            assert_eq!([&parts(x), &parts(y)], [first, second]);
            assert_eq!(self::lasting(x), lasting);
            for second in [0, 1, 4, 7, 21].map(|step| &all[(k + step) % all.len()]) {
            let end = catch_unwind(AssertUnwindSafe(fill));
            let fill = || {
            let kids = vec![number(kids as u64); kids];
            s.spawn(|| {
            }
            });
            };
        // SAFETY: no node is read after the drop.
        0 => closed_node(a, tag, flags, aux, top, weight, &kids, cells),
        ] {
        _ => open_node(a, tag, flags, aux, top, weight, &kids, mask, loose, &list),
        all.push((127, 23, aux, top, 255, kids.clone(), 0, 0, vec![]));
        assert!(!serves(&c, key, x) && serves(&c, other, y));
        assert!(!serves(&c, other, x) && same(kid(x, 0), key));
        assert!(catch_unwind(AssertUnwindSafe(over)).is_err());
        assert!(same(cell(&c, 0, key, x), T(0)) && same(cell(&c, 1, key, x), T(0)));
        assert!(same(cell(&c, 1, key, x), y) && same(cell(&c, 0, key, x), T(0)));
        assert!(same(link(&a, far), T(0)));
        assert!(serves(&c, other, x) && !serves(&c, key, plain) && !serves(&c, key, key));
        assert!(used(&a) <= 1 << 12 && used(&a) + 24 > 1 << 12);
        aux(t),
        flags(t),
        for ([x, y], [first, second]) in made {
        for (k, first) in all.iter().enumerate() {
        for (mask, loose, list) in [
        for _ in 0..3 {
        for kids in [100, 7, 1, 0] {
        for t in made {
        forget(&mut c);
        kids,
        l,
        let (mut a, _) = arena(lasting);
        let (mut a, _) = unsafe { reserve(lasting, 1 << 12) };
        let [x, y] = [(); 2].map(|()| closed_node(&mut a, 9, 0, 0, 0, 1, &[key], true));
        let all = [shapes(&[]), shapes(&[number(!0 >> 16), T(0)])].concat();
        let mut made = Vec::new();
        let mut made = Vec::new();
        let over = || closed_node(&mut lasting, 9, 0, aux, 0, 1, &[kid], false);
        let plain = closed_node(&mut a, 9, 0, 0, 0, 1, &[key], false);
        list,
        m,
        reset(&mut a, &mut c, 1 << 12);
        set_cell(&mut c, 1, key, x, y);
        set_link(&mut a, far, to);
        tag(t),
        top(t),
        weight(t),
        |a: &mut Arena, kids: usize| closed_node(a, 9, 0, 0, 0, 1, &vec![T(0); kids], false);
        }
        }
        }
        }
        }
        }
    (
    )
    // (no node has more before it)
    // SAFETY: each test reads a node only while its arena stands and has not been reset.
    all
    assert!(owns(&a, far) && !owns(&other, far) && !owns(&a, number(word(far) >> 16)));
    assert!(same(link(&a, near), over) && same(link(&a, linked), far));
    assert!(same(link(&other, linked), T(0)) && same(link(&a, linked), far));
    assert_eq!(age(&a, far), 0);
    for (aux, top) in [(0, 0), (u64::MAX, 0), (0, 0xff_ffff)] {
    for (lasting, aux) in [(true, 0), (true, 1), (false, 0)] {
    for _ in 0..2 {
    for aux in [0, 1] {
    for lasting in [true, false] {
    for to in [beyond, linked, number(5)] {
    leaf(4, 0, n)
    let ((mut lasting, _), (mut task, _)) = (arena(true), arena(false));
    let (key, other) = (number(1), number(2));
    let (m, l) = (mask(t), loose(t));
    let (mut a, _) = arena(true);
    let (mut a, mut c) = arena(false);
    let (mut other, _) = arena(true);
    let (tag, flags, aux, top, weight, kids, mask, loose, list) = parts.clone();
    let [linked, far] = [(); 2].map(|()| short(&mut a, 0));
    let beyond = short(&mut a, 0);
    let kid = closed_node(&mut task, 9, 0, 0, 0, 1, &[], false);
    let kids = Vec::from_iter((0..len(t)).map(|k| word(kid(t, k))));
    let kids = Vec::from_iter(kids.into_iter().map(T));
    let kids = Vec::from_iter(kids.iter().map(|&k| word(k)));
    let list = Vec::from_iter((0..listed(t)).map(|k| listed_at(t, k)));
    let list = Vec::from_iter(64..128);
    let mut all = Vec::new();
    let near = *row.iter().find(|&&it| age(&a, it) != 0).expect("in reach");
    let over = open_node(&mut a, 9, 8, 0, 0, 1, &[near], 0, 128, &list);
    let room = REACH - used(&a);
    let row = Vec::from_iter((0..60).map(|_| short(&mut a, 0)));
    let shared = Mutex::new((arena(true).0, T(0)));
    let short =
    match flags & 8 {
    set_link(&mut a, linked, far);
    set_link(&mut a, near, over);
    set_link(&mut other, linked, T(0));
    short(&mut a, room / 8);
    std::thread::scope(|s| {
    unsafe { reserve(lasting, 1 << 21) }
    }
    }
    }
    }
    }
    }
    }
    });
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Small enough for Miri (miri.sh), which judges each access; those named `threads` run under many schedules.
/// As the door does: one thread at a time makes lasting nodes and links them, and all read those that were made, with no lock.
/// Each shape of node, at the edges of each field.
/// What a node was made of: tag, flags, aux, top, weight, kids, mask, loose, list.
fn a_lasting_node_is_not_made_over_a_tasks() {
fn a_short_link_reaches_what_age_promises_and_holds_nothing_else() {
fn an_arena_is_filled_to_its_last_word_and_no_further() {
fn arena(lasting: bool) -> (Arena, Cells) {
fn cells_serve_one_key_until_they_are_forgotten() {
fn make(a: &mut Arena, parts: &Parts, cells: bool) -> T {
fn nodes_of_each_shape_read_back_beside_those_of_each_other() {
fn number(n: u64) -> T {
fn parts(t: T) -> Parts {
fn shapes(kids: &[T]) -> Vec<Parts> {
fn threads_read_nodes_while_their_neighbors_and_links_are_written() {
type Parts = (u8, u8, u64, u64, u8, Vec<u64>, u64, usize, Vec<usize>);
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;
use super::*;
}
}
}
}
}
}
}
}
}
}
}
