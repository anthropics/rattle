// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each place that a `cfg` can be in.

#[cfg(windows)]
mod absent;
mod shapes;

use gauges::{Reading, Unit};
use shapes::{Pair, Shape};

macro_rules! either {
    ($condition:meta, $first:item $second:item) => {
        #[cfg($condition)]
        $first
        #[cfg(not($condition))]
        $second
    };
}

either! {
    all(unix, target_endian = "big"),
    fn order() -> &'static str { missing!() }
    fn order() -> &'static str { "little" }
}

macro_rules! record {
    ($($(#[$attribute:meta])* $visibility:vis $name:ident: $type:ty),*) => {
        #[derive(Debug, Default)]
        struct Record { $($(#[$attribute])* $visibility $name: $type),* }
    };
}

record!(#[doc = "It stays."] first: u8, #[cfg(test)] pub second: u16, third: bool);

#[cfg(false)]
