











        self.width * self.depth
    // Only a short array has a default, so checking an impl needs its length.
    assert!(bare::<Floor>() == [0; 12]);
    assert!(bare::<House>() == [0; 24]);
    assert!(bare::<Room>() == [0; 6]);
    const fn area(&self) -> usize {
    Default::default()
    depth: usize,
    type Tiles = [u8; IN_FLOOR];
    type Tiles = [u8; IN_HOUSE];
    type Tiles = [u8; IN_ROOM];
    type Tiles: Default;
    width: usize,
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A length in an associated type may be a constant that uses the crate's types, its impls or another such length.
const IN_FLOOR: usize = size_of::<[<Room as Tiled>::Tiles; 2]>();
const IN_HOUSE: usize = size_of::<[<Floor as Tiled>::Tiles; 2]>();
const IN_ROOM: usize = Room { width: 2, depth: 3 }.area();
fn bare<T: Tiled>() -> T::Tiles {
fn main() {
impl Room {
impl Tiled for Floor {
impl Tiled for House {
impl Tiled for Room {
struct Floor;
struct House;
struct Room {
trait Tiled {
}
}
}
}
}
}
}
}
