// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A length in an associated type may be a constant that uses the crate's types, its impls or another such length.

trait Tiled {
    // Only a short array has a default, so checking an impl needs its length.
    type Tiles: Default;
}

struct Room {
    width: usize,
    depth: usize,
}

impl Room {
    const fn area(&self) -> usize {
        self.width * self.depth
    }
}

struct Floor;

struct House;

