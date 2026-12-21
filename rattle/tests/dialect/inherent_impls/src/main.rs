// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type has the members of just those inherent impls whose headers fit it.

/// Lookup finds these only where no inherent impl has them.
trait Fallback {
    fn name(&self) -> &'static str {
        "other"
    }

    fn kind() -> &'static str {
        "other"
    }
}

struct Pair<A, B>(A, B);

impl<A, B> Fallback for Pair<A, B> {}

impl<T> Pair<T, T> {
    fn name(&self) -> &'static str {
        "alike"
    }

    fn kind() -> &'static str {
        "alike"
    }
}

impl Pair<u8, u16> {
    fn name(&self) -> &'static str {
        "widening"
    }
}

impl<T> Pair<T, Option<T>> {
    fn name(&self) -> &'static str {
        "optional"
    }
}

fn repeated_parameters() {
    println!("{}, {}", Pair(1u32, 2).name(), Pair(1u8, 2u16).name());
    println!("{}, {}", Pair(true, Some(false)).name(), Pair(1u8, true).name());
