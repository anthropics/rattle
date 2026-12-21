// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each trait has enough impls for one head that the index tells them apart by a number.

macro_rules! for_lengths {
    ($name:ident) => {
        trait $name {}
        impl $name for [u8; 1] {}
        impl $name for [u8; 2] {}
        impl $name for [u8; 3] {}
        impl $name for [u8; 4] {}
        impl $name for [u8; 5] {}
        impl $name for [u8; 6] {}
        impl $name for [u8; 7] {}
        impl $name for [u8; 8] {}
        impl $name for [u8; 9] {}
        impl $name for [u8; 10] {}
    };
}

const THREE: usize = 1 + 2;

for_lengths!(Computed);
impl Computed for [u8; THREE] {}

for_lengths!(Generic);
impl<const N: usize> Generic for [u16; N] {}
impl Generic for [u16; 4] {}

