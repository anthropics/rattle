// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

static mut COUNTER: u32 = 0;

fn read_without_unsafe() -> u32 {
    COUNTER
}

fn main() {}