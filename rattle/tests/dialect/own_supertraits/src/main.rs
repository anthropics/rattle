// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type is bounded by its own trait, which fixes a type of the supertrait.

trait Timed {
    type Minutes;
}

trait Stop: Timed {
    type Next: Stop<Minutes = Self::Minutes>;

    fn next(&self) -> Self::Next;

    fn waited(&self) -> Self::Minutes;
}

struct Harbor {
    waited: u32,
}

struct Island {
    waited: u32,
}

impl Timed for Harbor {
    type Minutes = u32;
}

impl Timed for Island {
    type Minutes = u32;
}

impl Stop for Harbor {
