// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where an integer's first and last set bits are, and how many bits it needs.

use std::fmt::LowerHex;

const FIRST: Option<u32> = 0x0c40_u16.lowest_one();
const LAST: Option<u32> = (-77_i64).highest_one();
const FIRST_ALONE: i32 = (-0x0003_8000_i32).isolate_lowest_one();
const LAST_ALONE: u128 = 0x0000_0041_0000_0000_0000_0000_0000_0009_u128.isolate_highest_one();
const WIDTH: u32 = 300_usize.bit_width();

/// A line for each value: the two positions, and then the value with only that bit left.
fn ones<T: Copy + LowerHex + 'static>(
    name: &str,
    values: [T; 6],
    positions: [fn(T) -> Option<u32>; 2],
    alone: [fn(T) -> T; 2],
) {
    for value in values {
        let [first, last] = positions.map(|find| find(value));
        let [low, high] = alone.map(|keep| keep(value));
        println!("{name} {value:x}: {first:?} {last:?} {low:x} {high:x}");
    }
}

fn main() {
    ones(
        "u8",
        [0, 1, 1 << (u8::BITS - 1), 0b0011_0100, 0b1001_1000, u8::MAX],
        [u8::lowest_one, u8::highest_one],
        [u8::isolate_lowest_one, u8::isolate_highest_one],
    );
    ones(
        "u16",
        [0, 1, 1 << (u16::BITS - 1), 0x0a60, 0x8230, u16::MAX],
        [u16::lowest_one, u16::highest_one],
        [u16::isolate_lowest_one, u16::isolate_highest_one],
    );
    ones(
        "u32",
        [0, 1, 1 << (u32::BITS - 1), 0x0005_3c00, 0x9000_1400, u32::MAX],
        [u32::lowest_one, u32::highest_one],
        [u32::isolate_lowest_one, u32::isolate_highest_one],
    );
    ones(
        "u64",
        [0, 1, 1 << (u64::BITS - 1), 0x0000_0731_c000_0000, 0xc000_0000_0b00_0000, u64::MAX],
        [u64::lowest_one, u64::highest_one],
        [u64::isolate_lowest_one, u64::isolate_highest_one],
    );
    ones(
        "u128",
        [
            0,
            1,
            1 << (u128::BITS - 1),
            0x0000_0000_0000_0290_5000_0000_0000_0000,
            0x8000_0003_0000_0000_0000_0006_0000_0000,
            u128::MAX,
        ],
