// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops whose few turns are known when they are compiled.

use std::hint::black_box;

struct Loud(u64);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

#[inline(never)]
fn mapped(start: u16, gap: u16, wanted: usize) -> u32 {
    let stops: [u16; 4] = std::array::from_fn(|nth| start.wrapping_add(gap.wrapping_mul(nth as u16)));
    let squares = stops.map(|stop| u32::from(stop) * u32::from(stop));
    squares[wanted]
}

#[inline(never)]
fn skips_and_breaks(x: u64) -> u64 {
    let mut sum = 0;
    for i in 0..6u64 {
        if (x >> i) & 1 == 0 {
            continue;
        }
        if i + 3 == x {
            break;
        }
        sum += i * x;
    }
    sum
}

#[inline(never)]
fn first_above(items: &[u32; 5], floor: u32) -> Option<usize> {
    let mut i = 0;
    while i < 5 {
        if items[i] > floor {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline(never)]
fn counts_down(x: u32) -> (u32, u32) {
    let (mut left, mut product) = (7u32, 1u32);
    while left != 1 {
        product = product.wrapping_mul(x).wrapping_add(left);
        left -= 2;
    }
    (left, product)
}

#[inline(never)]
fn nested(rows: &[[u8; 3]]) -> u32 {
