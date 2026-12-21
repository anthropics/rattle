// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `const fn` gives the same while compiling as at run time.

const fn squares() -> [u16; 6] {
    let (mut all, mut index) = ([0; 6], 0);
    while index < 6 {
        all[index] = (index * index) as u16;
        index += 1;
    }
    all
}

const fn mix(left: i64, right: i64) -> i64 {
    (-left << 3) / right % 7 - (right >> 1)
}

const fn percent(share: f32) -> u8 {
    (share * 100.0) as u8
}

const fn half(number: u32) -> u32 {
    assert!(number % 2 == 0, "it is odd");
    match number {
        0 => unreachable!(),
        _ => number / 2,
    }
}
