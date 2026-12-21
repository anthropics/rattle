// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `where` bound on a wrapped parameter decides that type's associated type, even by a supertrait.

trait Crop {
    type Seed;
}

trait Harvest: Crop {
    fn gather(&self) -> Option<Self::Seed>;
}

struct Placard(u8);

impl Crop for Placard {
    type Seed = u8;
}

struct Fenced<P> {
    plot: P,
    is_open: bool,
}

impl<P: Crop> Crop for Fenced<P> {
    type Seed = P::Seed;
}

impl Harvest for Fenced<Placard> {
    fn gather(&self) -> Option<u8> {
        if self.is_open { Some(self.plot.0) } else { None }
    }
}

