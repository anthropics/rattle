// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! More traits have a method of this name than a lookup scans one by one.

macro_rules! crowd {
    ($($name:ident $owner:ident),*) => {
        $(
            pub trait $name { fn get(self) -> u64; }
            pub struct $owner;
            impl $name for $owner { fn get(self) -> u64 { 0 } }
        )*
    };
}

crowd!(
    T0 S0, T1 S1, T2 S2, T3 S3, T4 S4, T5 S5, T6 S6,
    T7 S7, T8 S8, T9 S9, T10 S10, T11 S11, T12 S12, T13 S13,
    T14 S14, T15 S15, T16 S16, T17 S17, T18 S18, T19 S19, T20 S20,
    T21 S21, T22 S22, T23 S23, T24 S24, T25 S25, T26 S26, T27 S27,
    T28 S28, T29 S29, T30 S30, T31 S31, T32 S32, T33 S33, T34 S34
);

#[derive(Clone, Copy)]
struct Small;

impl T3 for Small { fn get(self) -> u64 { 3 } }
impl T4 for &Small { fn get(self) -> u64 { 4 } }

fn by_bound<T: T3 + Copy>(it: &T) -> u64 { it.get() }
