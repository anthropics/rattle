// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `line!` and `column!` give the innermost call in the source that led to them.

type Place = (u32, u32);

macro_rules! here {
    () => { (line!(), column!()) };
}

macro_rules! label {
    () => { concat!(line!(), ":", column!()) };
}

macro_rules! call {
    ($name:ident) => { $name!() };
}

macro_rules! by_name {
    ($name:ident $($rest:tt)*) => { $name $($rest)* };
}

macro_rules! by_tree {
    ($name:tt ! $arguments:tt) => {
        fn from_trees() -> Place { $name ! $arguments }
    };
}

by_tree!(here!());

macro_rules! swapped {
    ($first:expr, $second:expr) => { [$second, $first] };
}

macro_rules! same {
    ($($token:tt)*) => { $($token)* };
}

macro_rules! function {
    ($name:ident, $called:ident, $value:expr) => {
        fn $name() -> [Place; 3] { [$called!(), $value, here!()] }
    };
}
