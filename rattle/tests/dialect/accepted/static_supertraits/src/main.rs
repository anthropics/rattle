







    assert!(*owned + *loaned == 35);
    let dime = 10;
    let loaned: <&Museum as Exhibit>::Piece<u8> = &dime;
    let owned: <Museum as Exhibit>::Piece<u8> = &25;
    type Piece<C: Coin> = &'a C;
    type Piece<C: Coin> = &'static C;
    type Piece<C: Coin>;
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An associated type's own parameter outlives every lifetime, if its bound's trait has a `'static` bound.
fn main() {
impl Coin for u8 {}
impl Exhibit for Museum {
impl<'a> Exhibit for &'a Museum {
struct Museum;
trait Coin: 'static {}
trait Exhibit {
}
}
}
}
