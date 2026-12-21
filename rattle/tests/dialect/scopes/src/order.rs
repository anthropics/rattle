// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

macro_rules! inner {
    () => { 10 };
}

fn before() -> u8 {
    assert!(matches!(1, 1));
    inner!()
}

#[macro_use]
mod open {
    macro_rules! inner {
        () => { 20 };
    }
}
