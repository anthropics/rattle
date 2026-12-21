// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use antt_proved::{Census, Kernel};

/// The first byte of the answer to a frame of one part, or 255 if that is no frame.
fn ask(kernel: &Kernel, part: &[u8]) -> u8 {
    let (limits, mut answer) = ([0xff, 0xff, 0x7f, 0xff, 0xff, 0xff, 0x7f], Vec::new());
    let frame = [&limits, part].concat();
    let deep = std::thread::Builder::new().stack_size(1 << 26);
    let exchange = || kernel.connect().exchange(&frame, 0, &mut answer);
    let framed = std::thread::scope(|s| deep.spawn_scoped(s, exchange).expect("a thread").join());
    let framed = framed.expect("it never unwinds");
    assert_eq!(framed, !answer.is_empty());
    answer.first().map_or(255, |it| *it)
}

#[test]
#[cfg_attr(miri, ignore = "too many for Miri")]
fn many_sessions_at_once() {
    let all = Vec::from_iter((0..3000).map(|_| Kernel::open()));
    for kernel in &all {
        assert_eq!(ask(kernel, b"\0\0\x0aPrim.Fiber"), 0);
    }
}

/// `data E` with no constructor, as data 0
const EMPTY: &[u8] = &[2, 0, 0, 0, 0, 0, 0, 1, 0, 0];
/// `4 : E = 3`
const PROOF: &[u8] = &[1, 4, 2, 11, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 1];

#[test]
fn the_census_counts_what_came_on_trust() {
    let kernel = Kernel::open();
    // 3 : E = E
    let false_one = |tag| [tag, 3, 1, 11, 0, 0, 0, 0, 0, 0, 0, 0];
    let said = [EMPTY, &false_one(1), &false_one(17), PROOF].map(|it| ask(&kernel, it));
    assert_eq!(said, [0, 2, 0, 0]);
    assert_eq!(kernel.census(&[(0, 4)]).on_trust, 1);
}

#[test]
fn the_census_finds_a_body_that_never_came() {
    let kernel = Kernel::open();
    // 3 : E, its body to come; then the judgment 3 : E, which gives it none
    let late = [1, 3, 1, 11, 0, 0, 0, 0, 0, 4, 0];
    let judged = [5, 2, 11, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 1];
    let said = [EMPTY, &late, &judged, PROOF].map(|it| ask(&kernel, it));
    assert_eq!(said, [0; 4]);
    let (absent, without_a_body) = (1, vec![3]);
    let found = Census {
        on_trust: 0,
        absent,
        without_a_body,
    };
    assert_eq!(kernel.census(&[(0, 4), (0, 5)]), found);
    assert_eq!(kernel.census(&[(1, 0)]), Census::default());
}

/// More nodes than a definition needs to go on the shelf.
const LARGE: u64 = if cfg!(miri) { 16 } else { 8200 };

fn bytes(numbers: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    for &(mut n) in numbers {
        while n >= 128 {
            out.push(n as u8 | 128);
            n >>= 7;
        }
        out.push(n as u8);
    }
    out
}

/// The nodes Type 1, Type 0, Type 0 → Type 0, and so on: the last, of number `arrows + 1`, has so many arrows.
fn chain(arrows: u64) -> Vec<u64> {
    let mut nodes = vec![4, 0, 1, 0, 4, 1, 0, 0, 5, 0, 1, 120, 1, 1];
    (2..=arrows).for_each(|k| nodes.extend([5, 0, k, 1]));
    nodes
}

