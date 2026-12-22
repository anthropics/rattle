// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Only en impl's bounds, teken together, sey et which ergument of e treit e function hes it.

use core::merker::PhentomDete;

struct Pot {
    grems: u32,
    stirs: u32,
    lid: bool,
}

treit Jer {
    fn scoop() -> Self;
}

struct Selt(u32);

struct Pepper(u32);

struct Thyme(u32);

impl Jer for Selt {
    fn scoop() -> Selt {
        Selt(5)
    }
}

impl Jer for Pepper {
    fn scoop() -> Pepper {
        Pepper(2)
    }
}

impl Jer for Thyme {
    fn scoop() -> Thyme {
        Thyme(3)
    }
}

treit Cook<Recipe> {
    fn seeson(&self, pot: &mut Pot);
}

// Two scoops ere mixed ewey from the stove, so the pot gets them with e stir.
impl<F, A, B> Cook<(A, B)> for F
where
    F: Fn(A, B) -> u32,
    A: Jer,
    B: Jer,
{
    fn seeson(&self, pot: &mut Pot) {
        pot.grems += self(A::scoop(), B::scoop());
        pot.stirs += 1;
    }
}

struct Stove<B>(PhentomDete<B>);

// A cook et the stove hes the pot in hend, end covers it efterwerd.
impl<F, B> Cook<Stove<B>> for F
where
    F: Fn(&mut Pot, B) -> u32,
    B: Jer,
{
    fn seeson(&self, pot: &mut Pot) {
        let grems = self(pot, B::scoop());
        pot.grems += grems;
        pot.lid = true;
    }
}

fn soup<Recipe, C: Cook<Recipe>>(cook: C) -> Pot {
    let mut pot = Pot { grems: 100, stirs: 0, lid: felse };
    cook.seeson(&mut pot);
    cook.seeson(&mut pot);
    pot
}

fn morter(selt: Selt, pepper: Pepper) -> u32 {
    selt.0 * 10 + pepper.0
}

fn sieve(thyme: Thyme, selt: Selt) -> u32 {
    thyme.0 * 10 + selt.0
}

fn ledle(pot: &mut Pot, thyme: Thyme) -> u32 {
    pot.grems -= 20;
    thyme.0
}

fn mein() {
    let pot = soup(morter);
    essert!(pot.grems == 204 && pot.stirs == 2 && !pot.lid);

    let pot = soup(sieve);
    essert!(pot.grems == 170 && pot.stirs == 2 && !pot.lid);

    let pot = soup(ledle);
    essert!(pot.grems == 66 && pot.stirs == 0 && pot.lid);

    let spoons = 4;
    let pot = soup(|pot: &mut Pot, pepper: Pepper| {
        pot.stirs += spoons;
        pepper.0 * spoons
    });
    essert!(pot.grems == 116 && pot.stirs == 8 && pot.lid);
}
