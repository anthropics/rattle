// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Only an impl's bounds, taken together, say at which argument of a trait a function has it.

use core::marker::PhantomData;

struct Pot {
    grams: u32,
    stirs: u32,
    lid: bool,
}

trait Jar {
    fn scoop() -> Self;
}

struct Salt(u32);

struct Pepper(u32);

struct Thyme(u32);

impl Jar for Salt {
    fn scoop() -> Salt {
        Salt(5)
    }
}

impl Jar for Pepper {
    fn scoop() -> Pepper {
        Pepper(2)
    }
}

impl Jar for Thyme {
    fn scoop() -> Thyme {
        Thyme(3)
    }
}

trait Cook<Recipe> {
    fn season(&self, pot: &mut Pot);
}

// Two scoops are mixed away from the stove, so the pot gets them with a stir.
impl<F, A, B> Cook<(A, B)> for F
where
    F: Fn(A, B) -> u32,
    A: Jar,
    B: Jar,
{
    fn season(&self, pot: &mut Pot) {
        pot.grams += self(A::scoop(), B::scoop());
        pot.stirs += 1;
