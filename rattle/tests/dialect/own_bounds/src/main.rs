// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A supertrait's binding goes through an alias whose bound is the trait that is being declared.

trait Tree {
    type Fruit;
}

struct Basket<T: Tree> {
    rows_walked: u8,
    picked: T::Fruit,
}

trait Carries {
    type Load;

    fn load(&self, trip: usize) -> Option<&Self::Load>;
}

trait Orchard: Carries<Load = Basket<Planted<Self>>> {
    type Grown: Tree;
}

type Planted<O: Orchard> = <O as Orchard>::Grown;

fn picked_on<O: Orchard>(orchard: &O, trip: usize) -> Option<&<Planted<O> as Tree>::Fruit> {
    let basket = orchard.load(trip)?;
    if basket.rows_walked == 0 { None } else { Some(&basket.picked) }
}

struct Pear;
