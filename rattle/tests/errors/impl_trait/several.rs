// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn pair() -> (impl Copy, impl Copy) {
    (1u8, 2u8)
}

fn mixes() {
    let (mut first, second) = pair();
    first = second;
}

fn things(all: &[u8]) -> impl Iterator {
    all.iter()
}

fn outlives_its_source() {
    let all = vec![1];
    let first = things(&all).next();
