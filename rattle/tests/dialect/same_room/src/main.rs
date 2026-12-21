// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable gets the result of a call that it is an argument of.

use std::hint::black_box;

#[derive(Clone, Copy, Debug)]
struct Large {
    words: [u64; 9],
    last: u64,
}

#[derive(Clone, Copy, Debug)]
enum Either {
    Left(Large),
    Right([u64; 12]),
}

#[inline(never)]
fn reversed(x: Large) -> Large {
    let w = x.words;
    Large { words: [w[8], w[7], w[6], w[5], w[4], w[3], w[2], w[1], w[0]], last: w[0] + x.last }
}

#[inline(never)]
fn crossed(x: Large, y: Large) -> Large {
    let mut result = Large { words: [0; 9], last: 0 };
    for i in 0..9 {
        result.words[i] = x.words[8 - i] + y.words[i];
    }
    result.last = x.words[0] + y.last;
    result
}

/// It writes its result before it reads its argument.
#[inline(never)]
fn late(x: Large) -> Large {
    let mut result = Large { words: [7; 9], last: 1 };
    black_box(&mut result);
    result.last += x.words[0] + x.last;
    result
}

#[inline(never)]
fn other_side(x: Either) -> Either {
    match x {
        Either::Left(it) => {
