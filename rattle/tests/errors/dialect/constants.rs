// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

const fn doubled(number: u8) -> u8 {
    number * 2
}

fn stop(_code: u8) -> ! {
    loop {}
}

fn chosen() -> u8 {
    1
}

const OVERFLOWS: u8 = doubled(200);
const _: () = assert!(doubled(2) == 5);
const STOPS: u8 = stop(chosen());
const LEAVES: u8 = 'early: { stop(break 'early chosen()) };
