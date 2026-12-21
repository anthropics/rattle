














            None => println!("trip {trip}: nothing"),
            Some(&(grade, grams)) => println!("trip {trip}: {grams} g of grade {grade}"),
        Basket { rows_walked: 0, picked: ('c', 95) },
        Basket { rows_walked: 2, picked: ('a', 410) },
        Basket { rows_walked: 5, picked: ('b', 1280) },
        match picked_on(&hillside, trip) {
        self.0.get(trip)
        }
    ]);
    fn load(&self, trip: usize) -> Option<&Basket<Pear>> {
    fn load(&self, trip: usize) -> Option<&Self::Load>;
    for trip in 0..4 {
    if basket.rows_walked == 0 { None } else { Some(&basket.picked) }
    let basket = orchard.load(trip)?;
    let hillside = Hillside(vec![
    picked: T::Fruit,
    rows_walked: u8,
    type Fruit = (char, u16);
    type Fruit;
    type Grown = Pear;
    type Grown: Tree;
    type Load = Basket<Pear>;
    type Load;
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A supertrait's binding goes through an alias whose bound is the trait that is being declared.
fn main() {
fn picked_on<O: Orchard>(orchard: &O, trip: usize) -> Option<&<Planted<O> as Tree>::Fruit> {
impl Carries for Hillside {
impl Orchard for Hillside {
impl Tree for Pear {
struct Basket<T: Tree> {
struct Hillside(Vec<Basket<Pear>>);
struct Pear;
trait Carries {
trait Orchard: Carries<Load = Basket<Planted<Self>>> {
trait Tree {
type Planted<O: Orchard> = <O as Orchard>::Grown;
}
}
}
}
}
}
}
}
}
