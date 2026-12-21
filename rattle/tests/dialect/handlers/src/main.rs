





















        let grams = self(pot, B::scoop());
        Pepper(2)
        pepper.0 * spoons
        pot.grams += grams;
        pot.grams += self(A::scoop(), B::scoop());
        pot.lid = true;
        pot.stirs += 1;
        pot.stirs += spoons;
        Salt(5)
        Thyme(3)
    A: Jar,
    assert!(pot.grams == 116 && pot.stirs == 8 && pot.lid);
    assert!(pot.grams == 170 && pot.stirs == 2 && !pot.lid);
    assert!(pot.grams == 204 && pot.stirs == 2 && !pot.lid);
    assert!(pot.grams == 66 && pot.stirs == 0 && pot.lid);
    B: Jar,
    B: Jar,
    cook.season(&mut pot);
    cook.season(&mut pot);
    F: Fn(&mut Pot, B) -> u32,
    F: Fn(A, B) -> u32,
    fn scoop() -> Pepper {
    fn scoop() -> Salt {
    fn scoop() -> Self;
    fn scoop() -> Thyme {
    fn season(&self, pot: &mut Pot) {
    fn season(&self, pot: &mut Pot) {
    fn season(&self, pot: &mut Pot);
    grams: u32,
    let mut pot = Pot { grams: 100, stirs: 0, lid: false };
    let pot = soup(ladle);
    let pot = soup(mortar);
    let pot = soup(sieve);
    let pot = soup(|pot: &mut Pot, pepper: Pepper| {
    let spoons = 4;
    lid: bool,
    pot
    pot.grams -= 20;
    salt.0 * 10 + pepper.0
    stirs: u32,
    thyme.0
    thyme.0 * 10 + salt.0
    }
    }
    }
    }
    }
    });
// A cook at the stove has the pot in hand, and covers it afterward.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Two scoops are mixed away from the stove, so the pot gets them with a stir.
//! Only an impl's bounds, taken together, say at which argument of a trait a function has it.
fn ladle(pot: &mut Pot, thyme: Thyme) -> u32 {
fn main() {
fn mortar(salt: Salt, pepper: Pepper) -> u32 {
fn sieve(thyme: Thyme, salt: Salt) -> u32 {
fn soup<Recipe, C: Cook<Recipe>>(cook: C) -> Pot {
impl Jar for Pepper {
impl Jar for Salt {
impl Jar for Thyme {
impl<F, A, B> Cook<(A, B)> for F
impl<F, B> Cook<Stove<B>> for F
struct Pepper(u32);
struct Pot {
struct Salt(u32);
struct Stove<B>(PhantomData<B>);
struct Thyme(u32);
trait Cook<Recipe> {
trait Jar {
use core::marker::PhantomData;
where
where
{
{
}
}
}
}
}
}
}
}
}
}
}
}
}
